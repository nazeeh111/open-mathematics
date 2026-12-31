"""Held-out electrode experiments with explicit model discrepancy.

Inversion uses a circular boundary-integral model with a uniform contact.
Measurements use independent mesh-conforming triangles, nonuniform contacts
and perturbed material parameters. All outputs are difference powers.
"""

import json
from pathlib import Path

import numpy as np

from inverse_physics import Experiment, Instrument
from inverse_physics.eit import Disk, PanelTank, optimal_power, pair
from inverse_physics.fem import FiniteTank

ROOT = Path(__file__).resolve().parents[1]
N = 16
A, H, Q = 0.102, 0.17, 2.0


def library():
    shapes = {}
    for place, c in (
        ("center", 0j),
        ("northwest", -0.29 + 0.27j),
        ("northeast", 0.29 + 0.27j),
        ("southwest", -0.29 - 0.27j),
        ("southeast", 0.29 - 0.27j),
    ):
        shapes[place + "-single"] = (Disk(c, np.sqrt(2) * A, Q),)
        for angle in (0, 45, 90, 135):
            shapes[place + "-" + str(angle)] = tuple(
                Disk(d.center + c, d.radius, d.contrast) for d in pair(A, H, np.deg2rad(angle), Q)
            )
    return shapes


def drives(restricted=False):
    theta = np.arange(N) * 2 * np.pi / N
    basis = [v(l * theta) for l in range(1, 4) for v in (np.cos, np.sin)]
    ids = np.arange(11 if restricted else N)
    tests = {}

    def put(name, j):
        x = np.zeros(N)
        x[ids] = j[ids] - np.mean(j[ids])
        tests[name] = x / np.linalg.norm(x)

    for k, j in enumerate(basis):
        put("C" + str(k // 2 + 1) if k % 2 == 0 else "S" + str(k // 2 + 1), j)
    for k, j in (
        (0, 1),
        (0, 2),
        (0, 3),
        (1, 2),
        (1, 3),
        (0, 4),
        (0, 5),
        (1, 4),
        (1, 5),
        (2, 3),
        (2, 5),
        (3, 4),
    ):
        put(f"mix{k + 1}{j + 1}", basis[k] + basis[j])
    return tests


def power(mat, tests):
    return np.array([x @ mat @ x for x in tests.values()])


def frontend(shapes):
    tank = PanelTank(N, panels=7, contact=0.04, modes=1800)
    bg = tank.response()
    return {k: bg - tank.response(v) for k, v in shapes.items()}


def make_truth(disks, seed, rings=45, changed=True):
    rng = np.random.default_rng(seed)
    contact = 0.04 * np.ones(N)
    if changed:
        contact *= rng.uniform(0.93, 1.07, N)
        disks = tuple(
            Disk(
                d.center + 0.002 * rng.uniform(-1, 1) + 0.002j * rng.uniform(-1, 1),
                d.radius * rng.uniform(0.996, 1.004),
                d.contrast * rng.uniform(0.992, 1.008),
            )
            for d in disks
        )
    model = FiniteTank(
        N, rings=rings, arcs=4 * (rings // 10 + 1), seed=seed, fitted=disks, contact=contact
    )
    r, _, defect = model.response(disks, return_fields=True)
    bg = model.response()
    return bg - r, defect, bg, r, disks


def calibration(tests):
    # Nonlibrary locations, orientations and radii. No withheld truth values here.
    cases = [
        (Disk(0.08 + 0.21j, 0.146, Q),),
        (Disk(-0.32 - 0.25j, 0.14, Q),),
        pair(0.101, 0.171, 0.35, Q),
        tuple(Disk(d.center - 0.24 + 0.28j, d.radius, Q) for d in pair(0.101, 0.163, 1.99, Q)),
    ]
    pred = frontend(dict(enumerate(cases)))
    ratios = []
    for i, d in enumerate(cases):
        truth, _, _, _, _ = make_truth(d, 124 + i)
        for t in tests:
            powers = power(pred[i], t)
            ratios.extend(abs(powers - power(truth, t)) / (0.002 + abs(powers)))
    # Calibration is empirical. A safety factor cannot certify unmodeled physics.
    return float(1.3 * max(ratios))


def make_lab(catalog, tests, discrepancy, noise, target="count"):
    reports = {w: (str(len(d)) if target == "count" else w) for w, d in library().items()}
    experiments = []
    for i, name in enumerate(tests):
        experiments.append(
            Experiment.simulate(
                name,
                1,
                catalog,
                lambda a, i=i: a[i],
                lambda a, i=i: noise + discrepancy * (0.002 + abs(a[i])),
            )
        )
    return Instrument(reports, experiments)


def play(lab, values, true_id):
    state, history = lab.full, []
    while not lab.accepted(state):
        name = lab.greedy(state)
        if name is None:
            break
        # Store the decision before the read. Planning cannot inspect the hidden table.
        pre = lab.predict(name, state)
        y = values[name]
        try:
            state = lab.observe(name, y, state)
        except ValueError:
            return {
                "status": "rejected",
                "history": history + [name],
                "survivors": [],
                "true_retained": False,
            }
        history.append(name)
        if len(lab.names(state)) >= len(pre):
            raise AssertionError("guaranteed progression failed")
    left = lab.names(state)
    status = "decided" if lab.accepted(state) else "unresolved"
    return {
        "status": status,
        "history": history,
        "survivors": list(left),
        "true_retained": true_id in left,
    }


def run():
    shapes = library()
    responses = frontend(shapes)
    menus = [drives(False), drives(True)]
    noise = 0.00012
    discrepancy = calibration(menus)
    print("calibrated relative envelope", discrepancy, flush=True)
    # The blind set is fixed by position in the library, not by solver residual.
    ids = [list(shapes)[i] for i in (0, 1, 2, 5, 7, 9, 10, 13, 16, 19, 20, 23)]
    readings, profiles = {}, {}
    for i, name in enumerate(ids):
        data = make_truth(shapes[name], 9211 + i)
        readings[name] = data[0]
        profiles[name] = data[-1]
        print(
            name,
            float(np.linalg.norm(data[0] - responses[name]) / np.linalg.norm(data[0])),
            flush=True,
        )
    result = {
        "seed_start": 9211,
        "calibration_start": 124,
        "noise_absolute": noise,
        "relative_allowance": discrepancy,
        "floor": 0.002,
        "menus": {},
    }
    demo = {
        "worlds": [],
        "allowance": discrepancy,
        "noise": noise,
        "floor": 0.002,
        "measured": {},
        "tests": {},
    }
    for k, tests in enumerate(menus):
        label = "restricted" if k else "full"
        demo["tests"][label] = {n: v.tolist() for n, v in tests.items()}
        predicted = {name: power(r, tests) for name, r in responses.items()}
        lab = make_lab(predicted, tests, discrepancy, noise)
        # A second policy resolves exact library IDs when possible.
        fine = make_lab(predicted, tests, discrepancy, noise, "shape")
        entries = []
        for i, name in enumerate(ids):
            rng = np.random.default_rng(711 + i + k * 230)
            y = power(readings[name], tests) + rng.uniform(-noise, noise, len(tests))
            bounds = noise + discrepancy * (0.002 + abs(predicted[name]))
            oracle = dict(zip(tests, y))
            episode = play(lab, oracle, name)
            fine_episode = play(fine, oracle, name)
            entry = {
                "id": name,
                "count": len(shapes[name]),
                "max_ratio_to_box": float(np.max(abs(y - predicted[name]) / bounds)),
                "count_policy": episode,
                "shape_policy": fine_episode,
            }
            demo["measured"].setdefault(name, {})[label] = y.tolist()
            entries.append(entry)
        result["menus"][label] = {
            "tests_available": len(tests),
            "cases": entries,
            "covered_all_channels": sum(v["max_ratio_to_box"] <= 1 for v in entries),
            "decided": sum(v["count_policy"]["status"] == "decided" for v in entries),
            "correct_decisions": sum(
                v["count_policy"]["status"] == "decided"
                and all(len(shapes[w]) == v["count"] for w in v["count_policy"]["survivors"])
                for v in entries
            ),
            "retained": sum(v["count_policy"]["true_retained"] for v in entries),
            "unresolved": sum(v["count_policy"]["status"] == "unresolved" for v in entries),
        }
        if not k:
            for name, geom in shapes.items():

                def pack(ds):
                    return [[d.center.real, d.center.imag, d.radius, d.contrast] for d in ds]

                demo["worlds"].append(
                    {
                        "id": name,
                        "disks": pack(geom),
                        "physical": pack(profiles[name]) if name in profiles else None,
                        "full": predicted[name].tolist(),
                    }
                )
        else:
            for w in demo["worlds"]:
                w[label] = predicted[w["id"]].tolist()
    # Out-of-family phantom with a negative perturbation. Positive catalog must abstain.
    outside = (Disk(-0.18 + 0.14j, 0.21, -0.6),)
    r_out = make_truth(outside, 867)[0]
    for k, tests in enumerate(menus):
        label = "restricted" if k else "full"
        predicted = {name: power(r, tests) for name, r in responses.items()}
        lab = make_lab(predicted, tests, discrepancy, noise)
        obs = dict(zip(tests, power(r_out, tests)))
        result["menus"][label]["unsupported"] = play(lab, obs, "outside")
        demo["measured"].setdefault("outside", {})[label] = list(obs.values())
    # Mesh refinement on an object with a signal much smaller than the raw response.
    d = pair(0.1, 0.155, 0.29, 2.0, 0.25 + 0.1j)
    high = PanelTank(N, panels=16, modes=4096)
    lo = PanelTank(N, panels=8, modes=2048)
    r0, r1 = high.response(), high.response(d, order=22)
    signal = r0 - r1
    ratio = np.linalg.norm(lo.response() - lo.response(d) - signal) / np.linalg.norm(signal)
    levels = []
    for rings in [16, 32, 48, 68]:
        diff, defect, _, r, _ = make_truth(d, 91, rings, False)
        levels.append(
            {
                "rings": rings,
                "pde_residual": defect,
                "raw_relative": np.linalg.norm(r - r1) / np.linalg.norm(r1),
                "signal_relative": np.linalg.norm(diff - signal) / np.linalg.norm(signal),
            }
        )
    result["refinement"] = {"panel_signal_8_vs_16": ratio, "FEM": levels}
    rival = high.response([Disk(0j, 0.10 * np.sqrt(2), 2.0)])
    paired = high.response(pair(0.10, 0.17, 0.42, 2.0))
    result["pair_power_optima"] = [
        optimal_power(rival, paired, list(range(m)))[0] for m in [16, 11, 6, 3]
    ]
    return result, demo


if __name__ == "__main__":
    meta, demo = run()
    Path(__file__).with_suffix(".json").write_text(json.dumps(meta, indent=2) + "\n")
    (ROOT / "work").mkdir(exist_ok=True)
    (ROOT / "work" / "tank_demo.json").write_text(json.dumps(demo, separators=(",", ":")))
    print({k: {i: t for i, t in v.items() if i != "cases"} for k, v in meta["menus"].items()})
    print(meta["refinement"])
