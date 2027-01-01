"""Dependency-free integrity and claim checks. Run with Python 3.10+."""

import hashlib
import json
import re
import subprocess
import sys
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))


def require(condition, reason):
    if not condition:
        raise SystemExit("FAILED: " + reason)


def digest(file):
    return hashlib.sha256(file.read_bytes()).hexdigest()


def check_hashes():
    manifest = ROOT / "SHA256SUMS"
    if not manifest.exists():
        print("Working copy, no archive manifest. Checking local claims.")
        return
    found = set()
    for line in manifest.read_text().splitlines():
        sha, name = line.split("  ", 1)
        f = ROOT / name
        require(
            name not in found
            and f.resolve().is_relative_to(ROOT)
            and f.is_file()
            and not f.is_symlink(),
            name,
        )
        require(sha == digest(f), name + " is different from the packaged version")
        found.add(name)
    require(
        {
            "README.md",
            "tools/verify.py",
            "paper/inverse-physics.pdf",
            "demo/index.html",
            "proofs/ball.py",
        }
        <= found,
        "incomplete manifest",
    )
    print("Manifest verified for", len(found), "files")


def record(stem):
    return json.loads((ROOT / "benchmarks" / (stem + ".json")).read_text())


def finite():
    from benchmarks.finite import run as trials
    from inverse_physics import Instrument
    from inverse_physics.certified import separation_lab
    from inverse_physics.cli import run
    from inverse_physics.dynamics import tracer
    from inverse_physics.networks import chain, star_triangle

    results, disks = trials()
    require(
        json.loads(json.dumps(results)) == record("finite"), "independent enumeration disagrees"
    )
    for name, lab in [("bridge", chain()), ("thermal", star_triangle()), ("disks", disks)]:
        spec = json.loads((ROOT / "examples" / (name + ".json")).read_text())
        require(Instrument.from_dict(spec).encode() == spec, "round trip " + name)
        require(lab.encode() == spec, "regenerate " + name)
        if name == "bridge":
            result = run(spec, [("tap4", "1/4")], fixed=True)
            require(result["next"] == "tap6" and result["fixed"]["cost"] == "3", "bridge replay")
    require(
        star_triangle().cheapest_pair("star", "triangle")["name"] == "Laplace-1",
        "thermal experiment",
    )
    lab, details = separation_lab()
    require(lab.cheapest_pair("one", "two")["name"] == "mixed", "disk separator")
    require(details["mixed"]["gap_lo"] > details["mixed"]["twice_noise"], "mixed interval")
    d = tracer(3)
    require(
        d.plan().cost == 3 and d.plan(fixed=True).cost == float("inf"), "irreversible experiment"
    )
    print("200 exhaustive comparisons, networks, dynamics and the mixed probe passed")


def check_math():
    run = subprocess.run(
        [sys.executable, "-B", str(ROOT / "proofs/ball.py")],
        check=True,
        capture_output=True,
        text=True,
        cwd=ROOT,
    )
    result = json.loads(run.stdout)
    require(result == json.loads((ROOT / "proofs/ball.json").read_text()), "ball proof arithmetic")
    require(all(a["scaled_derivative_lower"] > 0.5 for a in result["bounds"]), "ray inequalities")
    from benchmarks.spread import run as spread

    result = spread()
    require(
        json.loads(json.dumps(result, default=str)) == record("spread"),
        "continuous spread estimate",
    )
    lo, hi = result["bounds"]["half_separation"]
    require(lo <= F(1, 25) <= hi and hi - lo < F(1, 1000), "spread witness")
    end = record("enclosure")["steps"][-1]
    require(end["unprocessed"] == 0 and set(end["parameter_hulls"]) == {"two"}, "box hulls")
    for label in ("barrier", "noisy_wave", "mask", "separation", "order", "shift"):
        data = subprocess.run(
            [sys.executable, "-B", str(ROOT / "proofs" / (label + ".py"))],
            check=True,
            capture_output=True,
            text=True,
            cwd=ROOT,
        )
        require(
            json.loads(data.stdout)
            == json.loads((ROOT / "proofs" / (label + ".json")).read_text()),
            label + " arithmetic",
        )
    sweep = json.loads((ROOT / "proofs/equator.json").read_text())
    require(
        [x["dimension"] for x in sweep["bounds"]] == [2, 3]
        and all(
            x["from_size"] == 1
            and x["through"] == 16
            and min(x["margins_millionths"].values()) > 0
            and x["small_bound_truncated"] + 0.000001 < 0.92
            for x in sweep["bounds"]
        ),
        "equator proof records",
    )
    print(
        "Ball, interior barrier, noisy wall, two-height margins, polynomial identities and spread rerun. Size-sweep and subdivision records checked."
    )


def evidence():
    t, plan = record("tank"), record("tank_plan")
    require(all(v == t[k] for k, v in plan.items()), "water plan drift")
    require(len(plan["active"]) == 12 and len(plan["held_out_zero_based"]) == 16, "drive counts")
    require(not set(plan["active"]).intersection(plan["held_out_zero_based"]), "overlap")
    comparison = record("tank_comparison")
    require(
        abs(comparison["designed_mean"] - 0.19431) < 0.00002
        and abs(comparison["random_grand_mean"] - 0.22471) < 0.00002,
        "retrospective averages",
    )
    require(
        comparison["designed_lower_mean_count"] == 86 and len(t["phantoms"]) == 4, "replay counts"
    )
    for label, value in [("full", "1"), ("restricted", "2")]:
        rec = record("plans")[label]
        require(
            len(rec["exact_policy_replays"]) == 13
            and rec["adaptive"]["cost"] == rec["fixed"]["cost"] == value,
            "tank decision",
        )
    top = record("topology")
    require(
        top["components_by_shared_edges"] == [2, 1]
        and top["operator_residual_frobenius"][-1] < 1.0e-10
        and top["extra_8_electrode_operator_norm"] > 1.0e-6,
        "variable contrast bridge",
    )
    shape = record("cut")
    require(
        all(
            max(v["first_error"], v["moment_error"]) < 1.0e-10 and v["split"]["wall_min_turn"] > 0
            for v in shape["independent_fits"]
        ),
        "boundary fit",
    )
    require(
        all(
            v["first_error"] < 1.0e-5 and v["predetermined_gap"] > 4.0e-4
            for v in shape["held_out_transfer"]
        ),
        "boundary transfer",
    )
    wave = record("flow")
    require(wave["protocol"] == digest(ROOT / "benchmarks/wave_protocol.json"), "wave protocol")
    rows = wave["withheld"]["experiments"]
    require(
        rows[2]["order"] == 16 and rows[2]["mean"] < 0.0001 and rows[13]["mean"] > 0.1,
        "retained modes",
    )
    require(
        all(r["last_plane_fraction"] < 1 for r in record("annulus_search")["trials"])
        and all(r["last_t"] < 1 for r in record("homotopy")),
        "check whether plane endpoint actually reached",
    )
    require(
        all(not r["plane_endpoint"] for r in record("resonance")["trials"]),
        "resonant branch endpoint",
    )
    light = record("maxwell")
    require(
        len(light["logs"]) == 9
        and max(v["relative_error"] for v in light["logs"]) < 1.0e-11
        and light["survivors"] == ["2.8"],
        "LIGHTCONE record",
    )
    print("Recorded solver, water replay, wave, topology and LIGHTCONE checks passed")


def scattering_checks():
    info = record("ellipses")
    require(
        info["receivers"] == 192
        and info["holdout_count"] == 180
        and info["train_indices"] == list(range(0, 192, 16)),
        "ellipse split",
    )
    require(
        len(info["ellipses"]) == 3
        and all(
            row["solver"]["boundary_max"] < 1.0e-10
            and row["solver"]["relative_disagreement"] < 1.0e-13
            and row["decisions"][0]["holdout_rms"] < 1.0e-12
            and row["decisions"][2]["holdout_rms"] < 0.006
            for row in info["ellipses"]
        ),
        "ellipse trials",
    )
    require(
        all(
            c["readings"][-1]["focus_error"] < 0.003
            and c["readings"][-1]["control_order_change"] < 2.0e-6
            for c in info["controls"]
        ),
        "growth diagnostics",
    )
    require((ROOT / "docs/one-wave.gif").read_bytes()[:4] == b"GIF8", "cover graphic")
    print("Ellipse fits, focal diagnostics and cover checked")


def added_evidence():
    from math import sqrt

    waves = record("probe")["plane"]
    other = record("probe_independent")
    position = max(waves["placements"], key=lambda p: abs(p["readings"][1] - p["readings"][0]))
    require(
        len(waves["placements"]) == len(other["placements"]) == 120
        and position == waves["best"]
        and position["index"] == other["selected_index"] == 81
        and position["gap"] > 0.078
        and other["max_holdout_residual"] < 1.1e-8,
        "probe experiment",
    )
    for a, b in zip(waves["placements"], other["placements"]):
        require(
            a["index"] == b["index"]
            and len(a["readings"]) == len(b["values"]) == 2
            and max(abs(x - y) for x, y in zip(a["readings"], b["values"])) < 8.0e-15,
            "probe cross solver",
        )
    strip = record("strip")
    require(len(strip["checks"]) == 27, "network count")
    for item in strip["checks"]:
        n = item["n"]
        require(item["scalar_readings"] == n * (n - 1) // 2, "number of powers")
        if "truth" in item:
            data = [[v for row in item[k] for v in row] for k in ("truth", "recovered")]
            err = sqrt(sum((a - b) ** 2 for a, b in zip(*data)) / sum(a * a for a in data[0]))
            require(len(data[0]) == len(data[1]) == n * n and err < 1.2e-10, "matrix reproduction")
        require(item["relative_error"] < 1.2e-10, "matrix error")
    require(
        strip["stress"][-1]["recovered"] == 0 and strip["stress"][-2]["median_error"] > 0.029,
        "noise limitation",
    )
    finer = [q for q in record("contact_scan")["experiments"] if q["panels_per_site"] == 4]
    require(
        [q["n"] for q in finer] == [8, 12, 16, 24, 32]
        and finer[-1]["center_error"] < 0.0036
        and 0.16 < finer[-1]["signal_error"] < 0.161,
        "subpanel discrepancy",
    )
    masks = record("masks")
    row = next(p for p in masks["sequence"] if p["n"] == 16384)
    require(
        masks["reference_area"] - row["area"] > 0.32
        and row["gaps"][2] > 0.0149
        and row["gaps"][1] < 3.0e-6
        and row["halved_grid_change"] < 2.5e-9,
        "analytic area example",
    )
    require(
        len(masks["independent"]) == 16
        and all(
            abs(v["spectral"] - v["physical"]) < (0.00018 if v["rings"] == 64 else 0.00063)
            for v in masks["independent"]
        ),
        "independent physical mesh",
    )
    shapes = record("shape")
    require(len(shapes) == 3, "shape count")
    for name, case in shapes.items():
        require(
            [q["count"] for q in case["series"]] == [12, 24, 48, 96, 192]
            and case["withheld_normal_defect"] < 1.6e-8
            and case["fem"][-1]["trace_disagreement"] < 6.4e-5
            and case["fem"][-1]["area_error"] < 0.0001,
            name + " independent inversions",
        )
        for x in case["series"] + case["fem"]:
            require(
                abs(abs(case["area"] - x["area"]) - x["area_error"]) < 1.0e-13, "area discrepancy"
            )
    print("Probe, strip, contact, shape and unknown-geometry records checked")


def finite_data_checks():
    from statistics import mean, median

    for filename, protocol in [("paths", "path_protocol"), ("buffered", "buffered_protocol")]:
        require(
            record(filename)["protocol_sha256"]
            == digest(ROOT / "benchmarks" / (protocol + ".json")),
            filename + " protocol",
        )
    a = record("buffered")
    require(len(a["cases"]) == 24 and len(record("paths")["held"]) == 12, "case counts")
    for q in a["cases"] + [a["negative"]]:
        require(
            len(q["clean_readings"]) == 192 and q["diagnostics"]["refinement"] < 2e-13,
            "independent angular solve " + q["label"],
        )
    for i, eps in enumerate([1e-10, 1e-7]):
        for j, method in enumerate(["initial", "revised"]):
            row = a["summary"][2 * i + j]
            measurements = [q["tests"][i] for q in a["cases"]]
            require(
                row["method"] == method
                and row["error"] == eps
                and all(q["error"] == eps for q in measurements),
                "noise",
            )
            vals = [q[method]["overlap"] for q in measurements]
            require(
                abs(mean(vals) - row["mean"]) < 1e-12
                and median(vals) == row["median"]
                and min(vals) == row["worst"]
                and row["leaking"] == sum(q[method]["leaked_fraction"] > 0.1 for q in measurements)
                and row["below_90"] == sum(x < 0.9 for x in vals),
                "replay scores",
            )
        pair = a["negative"]["tests"][i]["revised"]
        require(
            pair["components"] == 1 and pair["overlap"] < 0.61, "reported two-component failure"
        )
    require(
        min(a["summary"][j]["mean"] for j in (1, 3)) > 0.97 and a["summary"][0]["leaking"] == 18,
        "pressure results",
    )
    q = record("crossed")
    require(len(q["grids"]) == 2 and q["grids"][-1]["sectors"] == 128, "two drive meshes")
    for g in q["grids"]:
        require(
            [item["radius"] for item in g["records"]] == [2**-j for j in range(2, 7)],
            "resolved radii",
        )
        for item in g["records"]:
            require(
                item["ideal_subspace"] > 0 and item["max_relative_residual"] < 2e-8,
                "electrical solve",
            )
            for p in item["powers"]:
                require(
                    abs(p["change"] - (p["before"] - p["after"])) < 1e-13
                    and p["lower"] - 1e-10 <= p["change"] <= p["upper"] + 1e-10,
                    "variational comparison",
                )
            for nu, old, new in zip(
                q["angular_eigen_exponents"], item["modal_exact"], item["modal_numeric"]
            ):
                power = item["radius"] ** (2 * nu)
                require(
                    abs(0.4 * power / (1 + 0.2 * power) - old) < 1e-13
                    and abs(new / old - 1) < (0.011 if g["sectors"] == 64 else 0.0028),
                    "transmission mode",
                )
    first, second = q["tensor"]["constructed_on_this_mesh"]["powers"]
    require(
        abs(first["change"]) < 1e-12
        and 0.0788 < second["change"] < 0.079
        and 0.028 < q["tensor"]["false_change_from_contact_drift"] < 0.029,
        "tensor null and drift",
    )
    print("Path failures, new boundary solver records, switched powers and separated modes checked")


def storage_checks():
    from inverse_physics.thermal import flux_box, rod_instrument, rod_slopes

    data = json.loads((ROOT / "benchmarks" / "thermal.json").read_text())
    require(
        data["strip_checks"] == 870 and data["n"] == 15 and data["step"] == "1/128", "rod count"
    )
    for key in ("centered", "skew"):
        group = data[key]
        known = key == "centered"
        require(
            group["errors"][-1] < 4.6e-11 and group["smallest_strip_margin"] > 1e-6,
            "independent rod solvers",
        )
        require(len(group["data"]) == 15, "one trial per slot")
        for slot, row in enumerate(group["data"], 1):
            require(len(row["flux"]) == 29 and row["slot"] == slot, "sensor grid")
            for i, reading in enumerate(row["flux"], 1):
                b = flux_box(15, slot, F(i, 30), F(1, 128), median_known=known)
                require(b.contains(reading), "pre-measurement flux intervals")
        for ratio, entry in group["decisions"].items():
            require(
                entry["histories"] == 30
                and entry["worst"] == (3 if known and ratio == "1/8" else 4),
                "rod replays",
            )
    for item in data["exact_seven"]:
        known = item["median_known"]
        m = rod_slopes(median_known=known)
        for w in item["widths"]:
            j = w["shots"]
            for kind in ("adaptive", "fixed"):
                require(str(m.width(j, fixed=kind == "fixed")) == w[kind], "slope threshold")
        for c in item["counts"]:
            lab = rod_instrument(ratio=c["ratio"], median_known=known)
            require(
                lab.adaptive().encode() == c["adaptive"] and lab.fixed().encode() == c["fixed"],
                "exact rod budgets",
            )
    example = json.loads((ROOT / "examples/rod.json").read_text())
    require(rod_instrument(median_known=True).encode() == example, "seven-slot table")
    print("870 flux intervals, 7-slot control thresholds and finite experiment plans checked")


def documents():
    for p in [ROOT / "README.md", ROOT / "THIRD_PARTY.md", *(ROOT / "docs").glob("*.md")]:
        for url in re.findall(r"\]\(([^)]+)\)", p.read_text()):
            if "://" not in url:
                require((p.parent / url.split("#")[0]).exists(), f"local link {p.name} to {url}")
    html = (ROOT / "demo/index.html").read_text()
    for part in ("ui.css", "decision.js", "wall.js", "lab.js"):
        require((ROOT / "demo" / part).read_text() in html, "embedded " + part)
    require(
        all(v not in html for v in ("fetch(", "XMLHttpRequest", "<script src=")),
        "runtime network dependency",
    )
    for paper in (
        "inverse-physics",
        "one-current",
        "contact-scan",
        "schiffer",
        "one-sided",
        "one-tone",
        "second-look",
        "two-drives",
    ):
        pdf = (ROOT / "paper" / (paper + ".pdf")).read_bytes()
        require(pdf.startswith(b"%PDF-") and b"%%EOF" in pdf[-80:], "PDF container " + paper)
    print("Local links, offline assets and PDF container checked")


if __name__ == "__main__":
    require(__debug__, "do not disable assertions")
    check_hashes()
    finite()
    check_math()
    evidence()
    added_evidence()
    scattering_checks()
    finite_data_checks()
    storage_checks()
    documents()
    print(
        "Verification complete. Full numerical regeneration, browser layout and review of PDE proofs are separate checks."
    )
