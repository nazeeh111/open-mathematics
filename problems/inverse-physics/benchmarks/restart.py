"""A measured-residual retry on the first eleven complex samples.

This is a development check on two known failures followed by a separate
seeded test with 128 unseen receiver angles per object. Both passes are
scored, and poses are selected using the eleven measurements only.
"""

import argparse
import hashlib
import json
from pathlib import Path

import numpy as np

from inverse_physics.maps import guarded_fit

from .maps import DIGEST, PROTOCOL, acquire, score, shape

BASE = Path(__file__).resolve().parent
SETTINGS = BASE / "restart_protocol.json"
FROZEN = "7a0a9c8d57dfb7000a32cc1ded592cabbc817ef7ed37b6629725fb86fc33b9cd"


def attempt(s, rule, i, seed):
    rng = np.random.default_rng(seed)
    truth = shape(s, i, rng)
    theta = np.arange(s["full_grid"]) * 2 * np.pi / s["full_grid"]
    menu = np.arange(len(theta)) % s["available_stride"] == 0
    measured = s["initial"]
    exact, diagnostics = acquire(s, truth, theta)
    angles = theta[menu]
    noisy = exact[menu] + s["noise_modulus"] * np.exp(2j * np.pi * rng.random(len(angles)))
    readings = noisy[measured]
    value, path, audit = guarded_fit(
        s["k"],
        s["incident"],
        angles[measured],
        readings,
        degree=s["degree_fitted"],
        start=s["initial_radius"],
        noise=s["noise_modulus"],
        order=s["mfs_order"],
        steps=s["max_iterations"],
        max_budget=s["budget"],
        trigger=rule["trigger"],
        trust=rule["trust"],
    )
    first = audit["base"]
    baseline = score(
        s, (np.array(first[-1]["parameters"]), first), truth, theta[~menu], exact[~menu]
    )
    selected = (
        baseline
        if audit["chosen"] == "base"
        else score(s, (value, path), truth, theta[~menu], exact[~menu])
    )
    return dict(
        case=i + 1,
        control=i >= s["n"],
        truth=truth.tolist(),
        diagnostics=diagnostics,
        data=np.c_[readings.real, readings.imag].tolist(),
        decision=audit["chosen"],
        base=baseline,
        selected=selected,
        retry=audit["restart"],
    )


def summarize(rows):
    def stats(k):
        return dict(
            median_wall=float(np.median([c[k]["wall_error"] for c in rows])),
            worst_wall=max(c[k]["wall_error"] for c in rows),
            median_unseen=float(np.median([c[k]["unseen_relative"] for c in rows])),
            worst_unseen=max(c[k]["unseen_relative"] for c in rows),
        )

    return dict(
        count=len(rows),
        triggered=sum(c["retry"] is not None for c in rows),
        chosen=sum(c["decision"] == "restart" for c in rows),
        better_wall=sum(c["selected"]["wall_error"] < c["base"]["wall_error"] for c in rows),
        worse_wall=sum(c["selected"]["wall_error"] > c["base"]["wall_error"] for c in rows),
        base=stats("base"),
        selected=stats("selected"),
    )


def run():
    assert hashlib.sha256(SETTINGS.read_bytes()).hexdigest() == FROZEN
    s = json.loads(PROTOCOL.read_text())
    rule = json.loads(SETTINGS.read_text())
    assert (
        rule["base_protocol_sha256"] == DIGEST == hashlib.sha256(PROTOCOL.read_bytes()).hexdigest()
    )
    total = s["n"] + s["out_of_class"]
    original = json.loads((BASE / "maps.json").read_text())["cases"]
    write = {}
    for group, seed, ids in (
        ("calibration", s["seed"], [0, 13]),
        ("validation", rule["seed"], range(total)),
    ):
        seeds = np.random.SeedSequence(seed).spawn(total)
        cases = []
        for i in ids:
            row = attempt(s, rule, i, seeds[i])
            if group == "calibration":
                expected = np.array(original[i]["decision"]["observations"])[s["initial"]]
                np.testing.assert_allclose(row["data"], expected, atol=1e-12, rtol=0)
                np.testing.assert_allclose(row["truth"], original[i]["truth"], atol=1e-12, rtol=0)
            print(
                group,
                row["case"],
                row["decision"],
                *(round(row[k]["wall_error"], 6) for k in ("base", "selected")),
                flush=True,
            )
            cases.append(row)
        write[group] = cases
    summary = {
        key: summarize(rows)
        for key, rows in (
            ("calibration", write["calibration"]),
            ("nominal", write["validation"][: s["n"]]),
            ("controls", write["validation"][s["n"] :]),
        )
    }
    print(summary)
    return dict(protocol=FROZEN, settings=rule, summary=summary, **write)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = run()
    if args.write:
        (BASE / "restart.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
