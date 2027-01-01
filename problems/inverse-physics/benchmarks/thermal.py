"""Independent physical checks for the movable sensor theorem.

Run python -m benchmarks.thermal --write from the project root. The two
solvers never provide predictions to the selector. They supply readings and
an independent convergence check for symmetric and skew triangular profiles.
"""

from __future__ import annotations

import argparse
import json
from fractions import Fraction as F
from math import ceil, log2
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import solve_banded

from inverse_physics.thermal import flux_box, rod_instrument, rod_slopes, slot

ROOT = Path(__file__).resolve().parents[1]
STEP = F(1, 128)
N = 15
SEED = 13073


def shoot(n, j, peak, h, positions):
    """Integrate from the insulated end with free normalization."""
    lo, hi = map(float, slot(n, j))
    mid = lo + (hi - lo) * float(peak)
    total = 2 / (hi - lo)
    state = np.array([1.0, 0.0])
    result = np.full(len(positions), np.nan)
    grid = (0.0, lo, mid, hi, 1.0)
    height = (1.0, 1.0, 1.0 + total, 1.0, 1.0)
    for i in reversed(range(4)):
        left, right = grid[i : i + 2]
        c0, c1 = height[i : i + 2]

        def rhs(x, y, left=left, right=right, c0=c0, c1=c1):
            return y[1], h * (c0 + (c1 - c0) * (x - left) / (right - left)) * y[0]

        ans = solve_ivp(
            rhs, (right, left), state, method="DOP853", dense_output=True, rtol=2e-13, atol=2e-15
        )
        if not ans.success:
            raise RuntimeError(ans.message)
        use = (positions >= left) & (positions <= right)
        if np.any(use):
            result[use] = -ans.sol(positions[use])[1]
        state = ans.y[:, -1]
    assert np.all(np.isfinite(result)) and state[0] > 0
    return result / state[0]


def elements(n, j, peak, h, subdivisions):
    """Independent piecewise linear Galerkin solve with constant cell averages."""
    cells = 4 * n * subdivisions
    coords = np.arange(cells + 1) / cells
    local = coords * (2 * n) - 2 * j + 1.5
    density = 1 + 4 * n * np.maximum(0, np.minimum(local / peak, (1 - local) / (1 - peak)))
    c = (density[1:] + density[:-1]) / 2
    ds = h * c / (6 * cells)
    a = cells + 2 * ds
    b = -cells + ds
    diagonals = np.zeros((3, cells))
    diagonals[0, 1:] = b[1:]
    diagonals[1, :] = a
    diagonals[1, :-1] += a[1:]
    diagonals[2, :-1] = b[1:]
    rhs = np.zeros(cells)
    rhs[0] = -b[0]
    temp = np.r_[1.0, solve_banded((1, 1), diagonals, rhs)]
    loads = h * c * (temp[1:] + temp[:-1]) / (2 * cells)
    return np.cumsum(loads[::-1])[::-1][2 * subdivisions :: 2 * subdivisions]


def classify(n, data, ratio, known):
    """Use only predictions made before each reading. Indices start at one."""
    traces = []
    for j, entry in enumerate(data, 1):
        for sign in (-1, 1):
            alive = list(range(1, n + 1))
            trace = []
            while len(alive) > 1:
                if known and ratio < F(1, 4):
                    i = 2 * alive[len(alive) // 2] - 1
                else:
                    i = 2 * alive[(len(alive) - 1) // 2]
                x = F(i, 2 * n)
                predicted = {
                    k: flux_box(n, k, x, STEP, ratio * STEP, median_known=known) for k in alive
                }
                obs = F(str(entry["flux"][i - 1])) + sign * ratio * STEP
                nxt = [k for k, b in predicted.items() if b.contains(obs)]
                assert j in nxt and len(nxt) < len(alive), (j, sign, i, alive, nxt)
                trace.append({"index": i, "remaining": len(nxt)})
                alive = nxt
            traces.append(trace)
    limit = ceil(log2(n + 1)) - 1 if known and ratio < F(1, 4) else ceil(log2(n))
    worst = max(map(len, traces))
    assert limit == worst
    return dict(
        profiles=len(data),
        histories=len(traces),
        worst=worst,
        samples=sum(map(len, traces)),
        example=traces[-1],
    )


def small():
    rows = []
    for known in (False, True):
        model = rod_slopes(7, median_known=known)
        widths = [
            {"shots": j, "adaptive": str(model.width(j)), "fixed": str(model.width(j, fixed=True))}
            for j in range(7)
        ]
        costs = []
        for ratio in ("1/8", "1/3", "1/2"):
            inst = rod_instrument(7, STEP, ratio, median_known=known)
            costs.append(
                dict(ratio=ratio, adaptive=inst.adaptive().encode(), fixed=inst.fixed().encode())
            )
        rows.append(dict(median_known=known, widths=widths, counts=costs))
    return rows


def run():
    rng = np.random.default_rng(SEED)
    n = N
    positions = np.arange(1, 2 * n) / (2 * n)
    levels = (8, 16, 32, 64)
    summary = {}
    checks = []
    for known, name in ((True, "centered"), (False, "skew")):
        trials = []
        discrepancy = np.zeros(len(levels))
        margin = np.inf
        for j in range(1, n + 1):
            peak = 0.5 if known else float(rng.choice([1, 2, 3, 5, 6, 7])) / 8
            flux = shoot(n, j, peak, float(STEP), positions)
            cert = []
            for i, z in enumerate(flux, 1):
                interval = flux_box(n, j, F(i, 2 * n), STEP, median_known=known)
                low, high = float(interval.lo[0]), float(interval.hi[0])
                margin = min(margin, z - low, high - z)
                assert low <= z <= high
                cert.append([low, high])
            checks.append(len(cert))
            for level, L in enumerate(levels):
                fem = elements(n, j, peak, float(STEP), L)
                discrepancy[level] = max(discrepancy[level], np.max(abs(fem - flux)))
            trials.append(dict(slot=j, peak=peak, flux=flux.round(14).tolist()))
        assert discrepancy[-1] < 1e-8 and 0 < margin
        assert np.min(discrepancy[:-1] / discrepancy[1:]) > 3.4
        summary[name] = dict(
            data=trials,
            smallest_strip_margin=float(f"{margin:.6g}"),
            errors=[float(f"{v:.6g}") for v in discrepancy],
            decisions={str(r): classify(n, trials, r, known) for r in (F(1, 8), F(1, 3))},
        )
    return dict(
        n=n,
        step=str(STEP),
        seed=SEED,
        cells=[4 * n * l for l in levels],
        strip_checks=sum(checks),
        exact_seven=small(),
        **summary,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    result = run()
    if args.write:
        (ROOT / "benchmarks/thermal.json").write_text(
            json.dumps(result, indent=2, allow_nan=False) + "\n"
        )
        lab = rod_instrument(7, STEP, "1/8", median_known=True)
        (ROOT / "examples/rod.json").write_text(json.dumps(lab.encode(), indent=2) + "\n")
    for name in ("centered", "skew"):
        row = result[name]
        print(
            name, "max flux errors", row["errors"], "minimum margin", row["smallest_strip_margin"]
        )
        for label, data in row["decisions"].items():
            print(label, data["histories"], "histories, worst depth", data["worst"])
    print(result["strip_checks"], "pre-measurement enclosures checked")


if __name__ == "__main__":
    main()
