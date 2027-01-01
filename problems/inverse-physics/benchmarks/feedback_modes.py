"""Cross-check the scalar-power simulator on rotated geometries.

This second implementation solves for complex multipoles on physical
disks, directly assembling every element of a real six-mode matrix.
It shares the circular transmission model with the benchmark. It does
not use the axis parity reduction or the single-disk automorphism series.
"""

import argparse
import json
from fractions import Fraction
from math import cos, sin, sqrt

import numpy as np

from benchmarks.feedback import BASE, POL, PROTOCOL, RADIUS, predicted
from inverse_physics.eit import Disk, modal_loss, pair
from inverse_physics.feedback import Drive


def model(case):
    a = float(RADIUS)
    q = float(2 * POL / (1 - POL))
    angle = case["axis"]
    if case["class"] == "pair":
        return pair(a, float(Fraction(case["spacing"])), angle, q)
    shift = case["shift"]
    r = a * sqrt(2 * case["scale"]) / (1 - shift**2)
    z = shift * complex(cos(angle), sin(angle))
    return (Disk(0j, r, q).mapped(z),)


def make_drive(v):
    return Drive("basis", tuple(zip(v[::2], v[1::2], strict=True)))


def run():
    main = json.loads((BASE / "feedback.json").read_text())
    axes = np.eye(6)
    plan = PROTOCOL
    rows = []
    for i, case in enumerate(main["worlds"]):
        disks = model(case)
        loss = modal_loss(disks, n=3, order=9, padding=72)
        larger = modal_loss(disks, n=3, order=13, padding=96)
        reference = np.diag([predicted(make_drive(x), case) for x in axes])
        for j in range(6):
            for k in range(j):
                v = (axes[j] + axes[k]) / sqrt(2)
                mixed = predicted(make_drive(v), case) - (reference[j, j] + reference[k, k]) / 2
                reference[j, k] = reference[k, j] = mixed

        def scaled(a, scale=plan["U"]):
            return float(np.linalg.norm(a, 2) / scale)

        rows.append(
            dict(
                index=i,
                reciprocity=scaled(loss - loss.T),
                modal_change=scaled(larger - loss),
                implementation_gap=scaled(larger - reference),
            )
        )
    maxima = {
        k: max(row[k] for row in rows)
        for k in ("reciprocity", "modal_change", "implementation_gap")
    }
    assert all(0 <= x < 2e-7 for x in maxima.values()), maxima
    return dict(
        results=rows,
        maximum=maxima,
        unit=plan["U"],
        orders=[9, 13],
        padding=[72, 96],
        metric="Real six by six power matrix, spectral norm divided by U",
        scope="Shared circular multipole model in separate implementations. Numerical comparison.",
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    data = run()
    print(len(data["results"]), data["maximum"])
    if parser.parse_args().write:
        (BASE / "feedback_modes.json").write_text(
            json.dumps(data, indent=2, allow_nan=False) + "\n"
        )
