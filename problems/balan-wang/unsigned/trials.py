"""Paired Gaussian amplitude-noise trials on fixed seven-row arrays.

This is a simulation. Bounds on the underlying exact designs come from
the separate algebraic and interval programs in this directory.
"""

import argparse
import csv
import hashlib
import itertools
import json
from pathlib import Path

import numpy as np

import endpoint
from lift import need, write_once

NAMES = ("minimum-ratio", "maximum-score", "harmonic", "random")
LEVELS = (0.0005, 0.005, 0.05, 0.15, 0.3)
SIGNS = np.array([[1, *s] for s in itertools.product([1, -1], repeat=6)], dtype=float)
SEED = 2026122801
SAMPLE = 4096


def point(A):
    return np.array(
        [
            [endpoint.midpoint(endpoint.interval(x)) / endpoint.SCALE for x in row]
            for row in A
        ]
    )


def arrays():
    C, Z = endpoint.data()
    x, B = endpoint.center(C, Z)
    H, s = endpoint.certify(C, Z, x, B)
    low = point(C) @ np.linalg.cholesky(point(H) * (2 * endpoint.SCALE / (s.lo + s.hi)))
    high = point(endpoint.prior()[0])
    t = np.pi * np.arange(7)[:, None] * np.array([1, 3]) / 7
    harmonic = np.column_stack((np.cos(t), np.sin(t))) / np.sqrt(2)
    random = np.random.default_rng(31120827).standard_normal((7, 4))
    random /= np.linalg.norm(random, axis=1)[:, None]
    frames = [low, high, harmonic, random]
    subsets = np.array(endpoint.pairs)
    for A, omega in zip(
        frames, [0.174766163498, 0.184524815564, None, None], strict=True
    ):
        need(abs(np.linalg.norm(A, axis=1).max() - 1) < 3e-13, "row normalization")
        score = min(np.linalg.svd(A[subsets], compute_uv=False)[:, -1])
        need(score > 0 and (omega is None or abs(score - omega) < 2e-12), "block check")
    return frames


def draw(b):
    rng = np.random.default_rng([SEED, b])
    x = rng.standard_normal((SAMPLE, 4))
    x /= np.linalg.norm(x, axis=1)[:, None]
    return x, rng.standard_normal((SAMPLE, 7))


def distance_sq(x, z):
    return np.minimum(np.sum((x - z) ** 2, axis=-1), np.sum((x + z) ** 2, axis=-1))


def estimate(A, x, y):
    # The projection onto the three complementary columns gives the
    # squared residual of an ordinary signed least-squares fit.
    Q = np.linalg.qr(A, mode="complete")[0][:, 4:]
    fit = np.linalg.pinv(A)
    best = np.full(len(y), float("inf"))
    out = np.empty_like(x)
    for s in SIGNS:
        v = y * s
        r = np.sum((v @ Q) ** 2, axis=1)
        keep = r < best
        best[keep] = r[keep]
        out[keep] = v[keep] @ fit.T
    return distance_sq(x, out)


def independently_check(A, x, y, errors):
    # Evaluate all 128 signings with the ordinary least squares solver.
    # Deliberately use amplitude residuals and both global signs here.
    sign = np.array(list(itertools.product([-1.0, 1.0], repeat=7)))
    for i in [0, 1, 137, len(x) - 1]:
        a = np.linalg.lstsq(A, (sign * y[i]).T, rcond=None)[0].T
        residual = np.sum((np.abs(a @ A.T) - y[i]) ** 2, axis=1)
        z = a[np.argmin(residual)]
        need(abs(distance_sq(x[i], z) - errors[i]) <= 1e-10, "independent recovery")


def block(frames, b):
    x, g = draw(b)
    all_results = []
    for sigma in LEVELS:
        values = []
        for A in frames:
            y = np.maximum(0, np.abs(x @ A.T) + sigma * g / 2)
            d = estimate(A, x, y)
            independently_check(A, x, y, d)
            values.append(d / sigma**2)
        diff = values[0] - values[1]
        all_results.append([[float(np.sum(y)), float(y @ y)] for y in [*values, diff]])
    return all_results


def experiment(folder, count):
    need(type(count) is int and count > 0, "blocks")
    frames = arrays()
    meta = dict(
        version=1,
        signals_per_block=SAMPLE,
        seed=SEED,
        levels=list(LEVELS),
        arrays=[np.round(A, 11).tolist() for A in frames],
    )
    token = hashlib.sha256(json.dumps(meta, sort_keys=True).encode()).hexdigest()
    folder.mkdir(exist_ok=True, parents=True)
    write_once(folder / "settings.json", meta)
    moments = np.zeros((len(LEVELS), len(NAMES) + 1, 2))
    for b in range(count):
        path = folder / f"part-{b:05d}.json"
        if not path.exists():
            v = block(frames, b)
            data = dict(block=b, settings=token, values=v)
            data["digest"] = hashlib.sha256(
                json.dumps(data, sort_keys=True).encode()
            ).hexdigest()
            write_once(path, data)
        data = json.loads(path.read_bytes())
        need(
            data.pop("digest")
            == hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest(),
            "changed checkpoint",
        )
        need(
            type(data["block"]) is int
            and data["block"] == b
            and data["settings"] == token,
            "mismatched settings",
        )
        z = np.array(data["values"])
        need(
            z.shape == moments.shape
            and np.isfinite(z).all()
            and (z[:, :, 1] >= 0).all(),
            "statistics",
        )
        need(
            np.allclose(z[:, 0, 0] - z[:, 1, 0], z[:, -1, 0], rtol=1e-10, atol=1e-9),
            "paired sums",
        )
        moments += z
        print("checked block", b, flush=True)
    n = SAMPLE * count
    out = []
    for sigma, series in zip(LEVELS, moments, strict=True):
        for name, (total, sq) in zip(
            [*NAMES, "minimum-ratio minus maximum-score"], series, strict=True
        ):
            avg = total / n
            variance = (sq - n * avg * avg) / (n - 1)
            need(variance >= 0, "variance")
            out.append(
                [str(sigma), name, str(n), f"{avg:.9f}", f"{(variance / n) ** 0.5:.9f}"]
            )
    return [
        [
            "sigma",
            "design",
            "trials",
            "mean_square_over_sigma_squared",
            "standard_error",
        ],
        *out,
    ]


def save_or_verify(result, path):
    if path.exists():
        with path.open(newline="") as f:
            previous = list(csv.reader(f))
        need(previous[0] == result[0] and len(result) == len(previous), "CSV shape")
        for row, old in zip(result[1:], previous[1:], strict=True):
            need(
                row[:3] == old[:3]
                and len(old) == 5
                and all(abs(float(row[i]) - float(old[i])) < 1e-7 for i in (3, 4)),
                "CSV values",
            )
        print("matched", path)
    else:
        with path.open("x", newline="") as f:
            csv.writer(f, lineterminator="\n").writerows(result)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--dir", type=Path, required=True)
    p.add_argument("--blocks", type=int, default=16)
    p.add_argument("--csv", type=Path, required=True)
    a = p.parse_args()
    save_or_verify(experiment(a.dir, a.blocks), a.csv)
