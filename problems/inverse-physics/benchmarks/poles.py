"""Pairs of nearly cancelling rational walls tested by two distinct representations.

Two discretizations of the nonlinear combined field equation use different
quadrature sites and coupling. A separate partial wave calculation predicts
the normalized difference to first order. Run with --write to save the table.
"""

import argparse
import json
from math import factorial
from pathlib import Path

import numpy as np

from inverse_physics.layers import far_field
from inverse_physics.poles import disk_response, pair, wall

BASE = Path(__file__).resolve().parent
K = 2.0
A = 1.0
INC = 0.31
ANGLES = 2 * np.pi * (np.arange(64) + 0.375) / 64
SPECS = ((1, 2.5, 0.165, 0.25), (2, 4.5, 0.16, 8.0))


def vector(v):
    return np.c_[v.real, v.imag].tolist()


def outcome(m, s, width, weight):
    terms = pair(m, s, width, weight=weight)
    # Uniform phase in the automorphism variable. The derivative near t=1
    # is chosen to spread the closest singularity over many panels.
    scale = np.sqrt(width / (2 - width))
    r = (1 - scale) / (1 + scale)
    leading = weight * width ** (s + 2 * m)
    actual = weight * width**s / factorial(2 * m)
    roots = 1 - width * np.arange(1, 2 * m + 1)
    linear = disk_response(K, A, INC, ANGLES, roots)
    limit = disk_response(K, A, INC, ANGLES, np.ones(2 * m))

    def sample(n, coupling, offset):
        walls = [wall(A, p, n, cluster=r, offset=offset) for p in terms]
        calculations = [far_field(K, INC, ANGLES, [w], coupling=coupling) for w in walls]
        min_cross = min(np.min((d.conj() * dd).imag / abs(d) ** 3) for _, d, dd in walls)
        return (
            calculations[0][0] - calculations[1][0],
            max(err for _, err in calculations),
            float(min_cross),
        )

    first, res0, c0 = sample(100, 1.6, 0.0)
    second, res1, c1 = sample(156, 2.4, 0.47)
    ratio = float(np.max(abs(second)) / leading)
    visible = float(np.max(abs(second)))
    return dict(
        m=m,
        smoothness=s,
        width=width,
        weight=weight,
        moment_norm=leading,
        wall_distance=actual,
        grid_peak=visible,
        ratio=ratio,
        min_sampled_curvature=min(c0, c1),
        cross_grid_relative=float(max(abs(second - first)) / visible),
        linear_relative=float(max(abs(second - leading * linear)) / visible),
        limit_relative=float(max(abs(second - leading * limit)) / visible),
        limit_peak=float(max(abs(limit))),
        system_residual=float(max(res0, res1)),
        raw_gap=vector(second),
        coarse_gap=vector(first),
        linear=vector(linear),
    )


def run():
    # Choose one receiver for the two limiting shape derivatives. The
    # decision uses neither finite-width predictions nor the layer solver.
    menu = np.array([disk_response(K, A, INC, ANGLES, np.ones(2 * m)) for m, *_ in SPECS])
    quality = np.min(abs(menu) / np.max(abs(menu), axis=1, keepdims=True), axis=0)
    choice = int(np.argmax(quality))
    print("Chosen before measurements", choice, float(quality[choice]), flush=True)
    records = []
    for m, s, w, weight in SPECS:
        for i in range(7):
            data = outcome(m, s, w * (0.8**i), weight)
            print(
                m,
                *(
                    f"{data[name]:.6g}"
                    for name in (
                        "width",
                        "wall_distance",
                        "grid_peak",
                        "ratio",
                        "cross_grid_relative",
                        "linear_relative",
                        "limit_relative",
                        "min_sampled_curvature",
                    )
                ),
                flush=True,
            )
            assert data["min_sampled_curvature"] > 0.9
            assert data["cross_grid_relative"] < 2.0e-4
            assert data["linear_relative"] < 0.002
            data["retained"] = abs(complex(*data["raw_gap"][choice])) / data["grid_peak"]
            records.append(data)
    return dict(
        k=K,
        radius=A,
        incident=INC,
        angles=ANGLES.tolist(),
        method="100 and 156 nodes on offset conformally graded grids, coupling 1.6 and 2.4",
        comparison="Complex disk derivative from Fourier convolution at the perturbed and limiting poles",
        design=dict(
            angles_used=1,
            limit_response=[vector(v) for v in menu],
            chosen=choice,
            quality=quality.tolist(),
            min_retained=min(row["retained"] for row in records),
        ),
        cases=records,
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    data = run()
    if args.write:
        (BASE / "poles.json").write_text(json.dumps(data, indent=2, allow_nan=False) + "\n")
