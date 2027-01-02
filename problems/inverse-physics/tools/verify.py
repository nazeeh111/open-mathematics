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
    for label in (
        "barrier",
        "noisy_wave",
        "mask",
        "separation",
        "order",
        "shift",
        "maps",
        "ends",
        "poles",
        "feedback",
        "power",
        "relative",
        "receivers",
        "jets",
        "twins",
        "sweep",
    ):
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


def mapped_checks():
    from math import dist, isclose
    from statistics import median

    grid = record("twins")
    single = json.loads((ROOT / "proofs/twins.json").read_text())
    continuous = json.loads((ROOT / "proofs/sweep.json").read_text())
    require(grid["first_angles"] == single["initial_degrees"], "equal receiver angles")
    require(grid["selected"] == single["best_receiver"] == 338, "whole-degree optimum")
    require(
        single["gap_upper_units_1e9"] < 53_890_000 < continuous["suggested_gap_lower_units_1e9"]
        and continuous["suggested_degrees"] == "10809/32"
        and continuous["maximizing_degrees"] == ["10807/32", "43243/128"]
        and continuous["area_gain_lower_millionths"] >= 74481
        and continuous["optimal_gap_upper_units_1e9"] - continuous["suggested_gap_lower_units_1e9"]
        <= 202,
        "continuous threshold, localization and area",
    )
    require(
        grid["disk_series_error"] < 1e-11
        and [z["sites"] for z in grid["layer_potential"]] == [144, 288]
        and all(
            max(z["trial_difference"], z["four_angle_gap"]) < 1e-11 for z in grid["layer_potential"]
        ),
        "independent numerical checks of trial data",
    )
    html = (ROOT / "demo/index.html").read_text()
    require(
        '"twins":' + json.dumps(grid, separators=(",", ":")) in html, "shipped receiver readings"
    )
    maps = record("maps")
    s = record("map_protocol")
    require(
        maps["settings"] == s
        and maps["protocol_sha256"]
        == digest(ROOT / "benchmarks/map_protocol.json")
        == "01b93569f99221d2c3d9b188202b87c4f4e94048276c093c2636999702947566",
        "angular protocol",
    )
    size = s["full_grid"] // s["available_stride"]
    remaining = set(range(size)) - set(s["initial"])
    require(size == 32 and len(remaining) == 21 and s["full_grid"] - size == 128, "held-out angles")
    require(len(maps["cases"]) == s["n"] + s["out_of_class"] == 20, "map count")

    def fit_record(row, rec):
        path = rec["history"]
        require(
            rec["iterations"] == len(path) - 1
            and rec["estimate"] == path[-1]["parameters"]
            and rec["residual"] == path[-1]["residual"]
            and all(u["residual"] > v["residual"] for u, v in zip(path, path[1:])),
            "fit path",
        )
        for z in path:
            p = z["parameters"]
            ratio = sum((j // 2) * abs(complex(*p[j : j + 2])) for j in range(3, len(p), 2)) / p[2]
            require(
                p[2] > 0
                and ratio <= s["budget"] + 1e-12
                and isclose(ratio, z["budget"], abs_tol=1e-12),
                "univalent fit",
            )
        a, b = rec["estimate"], row["truth"]
        m = max(len(a), len(b))
        require(
            isclose(
                dist(a + [0] * (m - len(a)), b + [0] * (m - len(b))),
                rec["coefficient_error"],
                abs_tol=1e-12,
            ),
            "coefficient error",
        )

    for number, row in enumerate(maps["cases"], 1):
        dec = row["decision"]
        scores = {int(i): v for i, v in dec["scores"].items()}
        require(
            number == row["case"]
            and row["control"] == (number > s["n"])
            and row["diagnostics"]["refinement"] < 1.3e-15
            and set(scores) == remaining
            and dec["next"] == min(scores, key=scores.get)
            and min(scores.values()) < dec["prior_trace"]
            and len(dec["forecasts"]) == len(dec["observations"]) == size,
            "chosen receiver and independent forward refinement",
        )
        for name in ("start", "adaptive", "fixed"):
            fit_record(row, row[name])
        if dec["next"] == s["fixed"]:
            require(row["fixed"] == row["adaptive"], "matched design")
    for name, rows in (("nominal", maps["cases"][: s["n"]]), ("controls", maps["cases"][s["n"] :])):
        out = maps[name]
        for method in ("start", "adaptive", "fixed"):
            for field, value in out[method].items():
                require(median(r[method][field] for r in rows) == value, "median " + field)
        require(
            sum(r["decision"]["next"] == s["fixed"] for r in rows) == out["ties"]
            and sum(r["adaptive"]["wall_error"] < r["fixed"]["wall_error"] for r in rows)
            == out["better_than_fixed"],
            "map design comparison",
        )
    require(
        maps["nominal"]["better_than_fixed"] == 3
        and maps["nominal"]["ties"] == 2
        and all(
            maps["cases"][13][k]["residual"] > 0.3 and maps["cases"][13][k]["wall_error"] > 0.5
            for k in ("fixed", "adaptive")
        ),
        "documented failed trial",
    )
    rerun = record("restart")
    rule = record("restart_protocol")
    require(
        digest(ROOT / "benchmarks/restart_protocol.json")
        == rerun["protocol"]
        == "7a0a9c8d57dfb7000a32cc1ded592cabbc817ef7ed37b6629725fb86fc33b9cd"
        and rule == rerun["settings"]
        and rule["base_protocol_sha256"] == maps["protocol_sha256"]
        and rule["seed"] != s["seed"],
        "retry protocol and separate seed",
    )
    fresh = rerun["validation"]
    require(
        len(fresh) == 20 and [r["case"] for r in rerun["calibration"]] == [1, 14],
        "separate cohorts",
    )
    for row in rerun["calibration"]:
        first = maps["cases"][row["case"] - 1]
        require(
            row["truth"] == first["truth"]
            and all(
                dist(first["decision"]["observations"][i], pair) < 1.0e-12
                for i, pair in zip(s["initial"], row["data"], strict=True)
            ),
            "calibration readings",
        )
    for name, rows in (
        ("calibration", rerun["calibration"]),
        ("nominal", fresh[:16]),
        ("controls", fresh[16:]),
    ):
        for r in rows:
            for key in ("base", "selected"):
                fit_record(r, r[key])
            a, b = r["base"], r["selected"]
            retry = r["retry"]
            require(
                (a["residual"] > rule["trigger"]) == (retry is not None) and len(r["data"]) == 11,
                "measured-only guard",
            )
            use = retry is not None and retry[-1]["residual"] < a["residual"]
            require(
                r["decision"] == ("restart" if use else "base")
                and (b["history"] == retry if use else b == a),
                "retry decision",
            )
            if retry:
                require(
                    all(
                        dist(u["parameters"], v["parameters"]) <= rule["trust"] + 1.0e-12
                        for u, v in zip(retry, retry[1:])
                    ),
                    "limited restart steps",
                )
        summary = rerun["summary"][name]
        require(
            summary["count"] == len(rows)
            and summary["triggered"] == sum(r["retry"] is not None for r in rows)
            and summary["chosen"] == sum(r["decision"] == "restart" for r in rows)
            and summary["better_wall"]
            == sum(r["selected"]["wall_error"] < r["base"]["wall_error"] for r in rows)
            and summary["worse_wall"]
            == sum(r["selected"]["wall_error"] > r["base"]["wall_error"] for r in rows),
            "retry counts",
        )
        for key in ("base", "selected"):
            for field, label in (("wall_error", "wall"), ("unseen_relative", "unseen")):
                values = [r[key][field] for r in rows]
                require(
                    max(values) == summary[key]["worst_" + label]
                    and median(values) == summary[key]["median_" + label],
                    "retry outcomes",
                )
    require(
        [i + 1 for i, r in enumerate(fresh) if r["retry"] is not None] == [6]
        and 1.52 < fresh[5]["base"]["wall_error"] < 1.53
        and fresh[5]["selected"]["wall_error"] < 0.0041
        and max(r["selected"]["wall_error"] for r in fresh[:16]) < 0.0125,
        "fresh retry scope",
    )
    print(
        "Exact four-angle collision, fifth receiver, 20 original fits, 2 development and 20 fresh cases checked."
    )


def pole_checks():
    from math import factorial, isclose

    obj = record("poles")
    rows = obj["cases"]

    def read(vals):
        require(len(vals) == 64, "pole experiment vector length")
        return [complex(*z) for z in vals]

    def peak(v):
        return max(map(abs, v))

    design = obj["design"]
    limit = list(map(read, design["limit_response"]))
    require(len(limit) == 2 and len(rows) == 14 and len(obj["angles"]) == 64, "pole protocol")
    quality = [min(abs(v[j]) / peak(v) for v in limit) for j in range(64)]
    idx = max(range(64), key=quality.__getitem__)
    require(
        idx == design["chosen"] == 50
        and isclose(quality[idx], 0.79401067, abs_tol=1e-8)
        and all(
            isclose(x, y, abs_tol=1e-13) for x, y in zip(quality, design["quality"], strict=True)
        ),
        "limiting design",
    )
    retained = []
    for i, item in enumerate(rows):
        m, s, width, weight = ((1, 2.5, 0.165, 0.25), (2, 4.5, 0.16, 8.0))[i // 7]
        w = width * 0.8 ** (i % 7)
        require(
            (item["m"], item["weight"], item["smoothness"]) == (m, weight, s)
            and isclose(w, item["width"]),
            "pole parameters",
        )
        e = weight * w ** (s + 2 * m)
        distance = weight * w**s / factorial(2 * m)
        require(
            isclose(e, item["moment_norm"]) and isclose(distance, item["wall_distance"]),
            "moment and real wall distances",
        )
        for start in (1, 2):
            curvature_bound = sum(
                weight
                * w ** (s + 1)
                * ((j * w) ** -2 + 2 * (j * w) ** -3)
                / (factorial(j - 1) * factorial(2 * m - j))
                for j in range(start, 2 * m + 1, 2)
            )
            require(curvature_bound < 0.23, "convex walls")
        raw = read(item["raw_gap"])
        coarse = read(item["coarse_gap"])
        approx = read(item["linear"])
        q = peak(raw)
        ratio = abs(raw[idx]) / q
        retained.append(ratio)
        grid_error = max(abs(x - y) for x, y in zip(raw, coarse, strict=True)) / q
        linear_error = max(abs(x - e * y) for x, y in zip(raw, approx, strict=True)) / q
        require(grid_error < 3.2e-5 and linear_error < 0.00088, "numerical pole comparisons")
        for actual, key in (
            (q, "grid_peak"),
            (q / e, "ratio"),
            (ratio, "retained"),
            (grid_error, "cross_grid_relative"),
            (linear_error, "linear_relative"),
        ):
            require(isclose(actual, item[key], rel_tol=2e-9, abs_tol=1.0e-15), "pole " + key)
    require(
        min(retained) > 0.657 and isclose(min(retained), design["min_retained"]),
        "fixed angle score",
    )
    print("Rational-wall gap, all 14 physical pairs and the limiting choice checked.")


def feedback_checks():
    from math import isclose

    from benchmarks.feedback import PROTOCOL
    from benchmarks.feedback import run as repeat
    from inverse_physics.feedback import SplitExperiment

    data = record("feedback")
    theory = json.loads((ROOT / "proofs/feedback.json").read_text())["bounds"]
    for label in ("fixed", "adaptive"):
        require(
            [PROTOCOL[label + "_" + side] for side in ("lower", "upper")] == theory[label],
            "decision bounds",
        )
    require(
        all(isclose(v, data["plan"][k], rel_tol=2e-13) for k, v in PROTOCOL.items()), "power scales"
    )
    regenerated = repeat()
    require(len(data["worlds"]) == 144 and len(data["episodes"]) == 1152, "scalar design count")
    for a, b in zip(data["worlds"], regenerated["worlds"], strict=True):
        require(a == b, "rotated inclusion parameters")
    for r in (data, regenerated):
        require(
            all(x["verdict"] == r["worlds"][x["index"]]["class"] for x in r["episodes"]),
            "wrong decision",
        )
        require(max(x["shots"] for x in r["episodes"] if x["adaptive"]) == 26, "adaptive trials")
        require(max(x["shots"] for x in r["episodes"] if not x["adaptive"]) == 60, "fixed trials")
        require(
            max(max(x["radius_four"]) for x in r["blocks"]) < 1.23e-10 * PROTOCOL["U"],
            "reflection bound",
        )
    for row, reg in zip(data["blocks"], regenerated["blocks"], strict=True):
        require(
            row["half_spacing"] == reg["half_spacing"] and row["sine"] == reg["sine"],
            "pair geometry",
        )
        for k in ("order_four", "order_five", "radius_four", "radius_five"):
            require(
                all(isclose(a, b, rel_tol=1e-13) for a, b in zip(row[k], reg[k], strict=True)),
                "reflection data",
            )
    for k, r in data["traces"].items():
        paired = data["traces"][k.split("-")[0] + "-fixed"]
        require(paired["case"] == r["case"] and paired["style"] == r["style"], "comparison design")
        test = SplitExperiment(1e-7, 0.5, 0.001, adaptive=r["adaptive"])
        for s in r["steps"]:
            drive = test.next_drive()
            require(
                drive.label == s["drive"]
                and (
                    drive.phase is None
                    and s["phase"] is None
                    or isclose(drive.phase, s["phase"], abs_tol=1e-12)
                ),
                "controller drive",
            )
            require(
                abs(s["raw_reply"] - s["computed_power"]) <= PROTOCOL["epsilon"], "error budget"
            )
            require(
                test.observe(s["raw_reply"]) == s["verdict"] and test.switch == s["switched"],
                "trace decision",
            )
        require(
            test.verdict == r["case"]["class"] and len(test.history) == r["shots"], "scalar replay"
        )
    modes = record("feedback_modes")
    require(
        [x["index"] for x in modes["results"]] == list(range(144))
        and isclose(PROTOCOL["U"], modes["unit"]),
        "mode trials",
    )
    for k in ("reciprocity", "implementation_gap", "modal_change"):
        vals = [x[k] for x in modes["results"]]
        require(min(vals) >= 0 and max(vals) == modes["maximum"][k] < 1.74e-8, "mode check " + k)
    print(
        "All 1,152 nonlinear decision trials repeated. Four transcripts and 144 modal comparisons checked."
    )


def band_checks():
    import math

    from benchmarks.bands import run as regenerate
    from inverse_physics.bands import DELTA, GAMMA, NOISE

    bounds = json.loads((ROOT / "proofs/power.json").read_text())
    archive = record("bands")
    require(
        bounds["adaptive"] == [25, 45] and bounds["fixed"] == [1830, 1972],
        "two-band integer bounds",
    )
    require(F(bounds["Gamma"]) == GAMMA and F(bounds["delta"]) == DELTA, "two-band scaling")
    require(
        archive == json.loads(json.dumps(regenerate())),
        "two nonlinear complete common prefixes and both last shots",
    )
    scale = archive["normalized_scale"]
    require(
        archive["unit"] == str(GAMMA / scale) and F(archive["safe_normalized_noise"]) == NOISE,
        "power normalization",
    )
    for plan in ("adaptive", "fixed"):
        trial = archive[plan]
        require(len(trial["readings"]) == trial["budget"] == bounds[plan][1], "power replay length")
        for i, (a, b, y) in enumerate(trial["readings"]):
            if i < trial["common"]:
                require(
                    max(abs(y - a), abs(y - b)) + 1 < NOISE * scale,
                    "one reply must fit both power intervals",
                )
            else:
                require(
                    y is None and (abs(a - b) - 2) ** 2 > 2 * (F(999, 1000) * scale) ** 2,
                    "disjoint last intervals",
                )
    weak = record("bands_weak")
    require(
        len(weak["rows"]) == 6 and weak["resolutions"] == [[12, 9, 43], [19, 15, 64]],
        "weak solver scope",
    )
    for row in weak["rows"]:
        v = row["normalized"]
        ref = row["reference"]
        require(
            len(v) == 11
            and all(len(y) == 11 for y in v)
            and len(ref) == 5
            and all(len(t) == 5 for t in ref),
            "weak matrix dimensions",
        )
        require(
            0 <= row["discretization_gap"] < 1.7e-9 and 0 <= row["formula_gap"] < 3.4e-12,
            "observed weak bounds",
        )
        require(
            0 <= row["reciprocity"] < 3e-15 and row["scaled_residual"] < 4e-16,
            "reciprocity and residual",
        )
        require(all(math.isfinite(y) for line in v for y in line), "weak finite")
        require(
            max(abs(v[i][j] - ref[i][j]) for i in range(5) for j in range(5))
            <= row["formula_gap"] + 1e-16,
            "weak discrepancy entries",
        )
        require(
            max(abs(v[i][j] - v[j][i]) for i in range(11) for j in range(11)) < 3e-15,
            "weak matrix symmetry",
        )
    print(
        "Two-band proof, exact replays at 45 and 1972 shots, and six separate matrix records checked."
    )


def wall_checks():
    from benchmarks.receiver_replay import audit
    from inverse_physics.receivers import ReceiverPlan

    plan = ReceiverPlan.read(ROOT / "proofs/receiver-plan.json")
    require(plan.count == 64 and plan.interval == (F(1, 2400000), F(1, 1500000)), "receiver scales")
    result = audit(plan, record("receiver_readings"))
    require(
        result["identified"] == 1024
        and result["longest"] == 6
        and result["max_scaled_prediction_difference"] < 1e-5,
        "receiver readings",
    )
    data = record("receiver_check")
    require(
        data["unselected_angles"] == 113
        and data["wall_numbers"] == list(range(1, 65))
        and data["split_angles"] == 63,
        "independent wall data",
    )
    require(
        [q["nodes"] for q in data["comparisons"]] == [896, 1024]
        and all(
            0 < q["max_scaled_at_splits"] < 6.47e-8 and 0 < q["max_scaled_elsewhere"] < 6.47e-8
            for q in data["comparisons"]
        ),
        "combined field",
    )
    cert = json.loads((ROOT / "proofs/receivers.json").read_text())
    require(
        cert["adaptive_minimum"] == 6
        and cert["fixed_minimum"] == 63
        and cert["distinct_splits"] == 63
        and cert["bounds_units_1e8"]["per_side_radius"] < 19493100
        and cert["minimum_projection_gap_units_1e7"] >= 8544067,
        "wrong comparison bounds",
    )
    hard = json.loads((ROOT / "proofs/relative.json").read_text())
    endpoints = [
        (57497, 57510, 13),
        (26501, 26512, 20),
        (12530, 12539, 28),
        (10529, 10540, 37),
        (22411, 22441, 47),
        (15588, 15658, 57),
    ]
    for j, (row, (a, b, d)) in enumerate(zip(hard["samples"], endpoints, strict=True)):
        require(
            row["order"] == 20 + 8 * j
            and F(a, 10 ** (d + 4))
            <= F(row["gap_min"], hard["scale"])
            <= F(row["gap_max"], hard["scale"])
            <= F(b, 10 ** (d + 4)),
            "wall instability bounds",
        )
        x, y, r = row["receiver"]
        require(
            x * x + y * y == r * r and F(row["radial_gap"]) == F(1, 50 * row["order"] ** 3),
            "wave example units",
        )
    print(
        "64 walls, three independent grids, 1024 noisy identifications and six gap enclosures checked."
    )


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
        "exterior-maps",
        "four-receivers",
        "one-or-two",
        "power-of-feedback",
        "one-wave-menu",
        "wall-detail",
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
    mapped_checks()
    pole_checks()
    feedback_checks()
    band_checks()
    wall_checks()
    documents()
    print(
        "Verification complete. Full numerical regeneration, browser layout and review of PDE proofs are separate checks."
    )
