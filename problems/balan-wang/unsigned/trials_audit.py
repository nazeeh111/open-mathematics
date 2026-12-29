"""An alternate reconstruction of all 25 cells in comparison.csv.

Uses the same design data and random stream. Maximizes projection energy
and solves normal equations, without using the estimator in trials.py.
Uses only the comparison CSV and the mathematical inputs, not trial caches.
"""

import argparse
import csv
import json
from pathlib import Path

import numpy as np

import endpoint

BASE = Path(__file__).resolve().parent


def require(ok, message):
    if not ok:
        raise ValueError(message)


def matrices():
    # Complement of the seven-point chart, formed directly in double precision.
    f = (1 + np.sqrt(5)) / 2
    k = (f + np.sqrt(5 + 9 * f)) / 2
    a = 1 + k / f**2
    b = 2 * f - 1 + k * (2 * f - 3)
    c = k / f
    d = (k + 1) / f
    Z = np.array([[1, -c, a], [d, -k, b], [a, -k, a], [c, -c, 1]])
    X = np.vstack([-Z.T, np.eye(4)])
    y = endpoint.center(*endpoint.data())[0]
    h = np.zeros((4, 4))
    h[np.triu_indices(4)] = [z / y[10] for z in y[:10]]
    low = X @ np.linalg.cholesky(h + np.triu(h, 1).T)
    eq = json.loads((BASE.parent / "four/certificates/class-06.json").read_text())
    high = np.zeros((7, 4))
    high[np.tril_indices(7, m=4)] = [v / 10**60 for v in eq["center"][:22]]
    angles = np.exp(1j * np.pi * np.outer(np.arange(7), [1, 3]) / 7)
    trig = np.concatenate((angles.real, angles.imag), axis=1) / np.sqrt(2.0)
    rand = np.random.default_rng(31120827).standard_normal(28).reshape((7, 4))
    rand /= np.sqrt(np.sum(rand * rand, axis=1))[:, None]
    return [low, high, trig, rand]


def solve_all(A, x, y):
    # Fix the last sign here. A simultaneous sign reversal is immaterial.
    signs = 1.0 - 2.0 * ((np.arange(64)[:, None] >> np.arange(7)) & 1)
    H = np.linalg.solve(A.T @ A, A.T)
    P = A @ H
    left, right = np.triu_indices(7, 1)
    weights = (signs[:, left] * signs[:, right] * P[left, right]).T
    choice = np.argmax((y[:, left] * y[:, right]) @ weights, axis=1)
    recovered = (y * signs[choice]) @ H.T
    recovered *= np.where((x * recovered).sum(axis=1) < 0, -1.0, 1.0)[:, None]
    return np.sum((x - recovered) ** 2, axis=1)


def audit(path):
    with path.open(newline="") as f:
        rows = list(csv.reader(f))
    require(
        rows[0]
        == [
            "sigma",
            "design",
            "trials",
            "mean_square_over_sigma_squared",
            "standard_error",
        ]
        and len(rows) == 26,
        "CSV header or shape",
    )
    names = [
        "minimum-ratio",
        "maximum-score",
        "harmonic",
        "random",
        "minimum-ratio minus maximum-score",
    ]
    levels = [0.0005, 0.005, 0.05, 0.15, 0.3]
    A = matrices()
    values = np.empty((5, 5, 65536))
    for b in range(16):
        rng = np.random.default_rng([2026122801, b])
        x = rng.normal(size=(4096, 4))
        x = x / np.sqrt((x * x).sum(axis=1, keepdims=True))
        error = rng.normal(size=(4096, 7))
        for j, sigma in enumerate(levels):
            segment = values[j, :, 4096 * b : 4096 * (b + 1)]
            for i, M in enumerate(A):
                y = np.clip(abs(x @ M.T) + error * (sigma / 2), 0, None)
                segment[i] = solve_all(M, x, y) / sigma**2
            segment[4] = segment[0] - segment[1]
        print("direct projection", b + 1, "of 16", flush=True)
    gap = 0.0
    for j, scale in enumerate(levels):
        for i, name in enumerate(names):
            row = rows[1 + 5 * j + i]
            require(
                len(row) == 5
                and (float(row[0]), row[1], int(row[2])) == (scale, name, 65536),
                "metadata",
            )
            for estimate, field in zip(
                [values[j, i].mean(), values[j, i].std(ddof=1) / 256.0],
                row[3:],
                strict=True,
            ):
                e = abs(estimate - float(field))
                require(e < 1.0e-7, "mean or standard error")
                gap = max(gap, e)
    print("All 25 rows matched, maximum difference from printed values", gap)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path", type=Path, nargs="?", default=BASE / "comparison.csv")
    audit(p.parse_args().path)
