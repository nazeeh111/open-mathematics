"""Replay the exact 5-to-4 rejection-deletion certificate."""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path

SHORT_GRID = 40
LONG_GRID = 80
WEIGHT_SCALE = 10**7
MARGIN = Q(7, 10_000)
CERTIFICATE = Path(__file__).with_name("weights.json")

SHORT = list(combinations(range(4), 2))
LONG = list(combinations(range(5), 2))


def zeros(word, length):
    return tuple(index for index in range(length) if index not in word)


def cut(word, comparator, length, q):
    high = sum(i < j for i, j in zip(word, comparator))
    low = sum(i < j for i, j in zip(zeros(word, length), zeros(comparator, length)))
    return high + q * (2 - high + low)


def prophet(length, q):
    return sum(
        min(2, count) * comb(length, count) * q**count * (1 - q)**(length - count)
        for count in range(length + 1)
    )


def projected_cut(word, comparator, q):
    projected = (tuple(i - (i > zero) for i in word) for zero in zeros(word, 5))
    return sum(cut(short_word, comparator, 4, q) for short_word in projected) / 3


def long_rows():
    return [
        [cut(word, comparator, 5, q) / prophet(5, q) for word in LONG]
        for layer in range(1, LONG_GRID + 1)
        for q in (Q(layer, LONG_GRID),)
        for comparator in LONG
    ]


def target_rows(comparator, interval):
    left = Q(interval, SHORT_GRID)
    right = Q(interval + 1, SHORT_GRID)
    intercept = prophet(4, left)
    slope = 4 * ((1 - left)**3 + 3 * left * (1 - left)**2)
    rows = []
    for q in (left, right):
        tangent = intercept + slope * (q - left)
        if tangent > 0:
            rows.append([projected_cut(word, comparator, q) / tangent for word in LONG])
        else:
            assert q == 0
    return rows


def solve_weights(long, target):
    import numpy as np
    from scipy.optimize import linprog

    inequality = np.column_stack([long.T, np.ones(len(LONG))])
    equality = np.array([[1] * len(long) + [0]])
    result = linprog(
        [0] * len(long) + [-1],
        A_ub=inequality,
        b_ub=target,
        A_eq=equality,
        b_eq=[1],
        bounds=[(0, None)] * len(long) + [(None, None)],
        method="highs",
    )
    assert result.success, result.message
    rounded = np.rint(result.x[:-1] * WEIGHT_SCALE).astype(int)
    rounded[rounded.argmax()] += WEIGHT_SCALE - int(rounded.sum())
    return [[index, int(weight)] for index, weight in enumerate(rounded) if weight]


def combination(weights, rows):
    assert all(0 <= row < len(rows) and weight > 0 for row, weight in weights)
    assert sum(weight for _, weight in weights) == WEIGHT_SCALE
    return [
        sum(weight * rows[row][index] for row, weight in weights) / WEIGHT_SCALE
        for index in range(len(LONG))
    ]


def write_weights(all_weights):
    compact_rows = [json.dumps(row, separators=(",", ":")) for row in all_weights]
    CERTIFICATE.write_text("[\n" + ",\n".join(compact_rows) + "\n]\n")


def generate():
    import numpy as np

    rows = long_rows()
    long = np.array(rows, dtype=float)
    all_weights = []
    for comparator in SHORT:
        for interval in range(SHORT_GRID):
            targets = target_rows(comparator, interval)
            tightest = np.array(targets, dtype=float).min(axis=0)
            shared = solve_weights(long, tightest)
            mix = combination(shared, rows)
            if all(min(a - b for a, b in zip(target, mix)) >= MARGIN for target in targets):
                all_weights.append([shared])
            else:
                all_weights.append(
                    [solve_weights(long, np.array(target, dtype=float)) for target in targets]
                )
    write_weights(all_weights)


def verify():
    all_weights = json.loads(CERTIFICATE.read_text())
    rows = long_rows()
    assert len(all_weights) == len(SHORT) * SHORT_GRID
    margin = None
    for short_index, comparator in enumerate(SHORT):
        for interval in range(SHORT_GRID):
            weights = all_weights[short_index * SHORT_GRID + interval]
            targets = target_rows(comparator, interval)
            if len(weights) == 1:
                weights = weights * len(targets)
            assert len(weights) == len(targets)
            for target, endpoint_weights in zip(targets, weights):
                mix = combination(endpoint_weights, rows)
                local_margin = min(upper - lower for upper, lower in zip(target, mix))
                margin = local_margin if margin is None else min(margin, local_margin)
    assert margin >= MARGIN, margin
    print(f"All {len(all_weights)} interval certificates verified. Minimum margin {float(margin):.9g}.")


def main():
    if not __debug__:
        raise SystemExit("Run this verifier without Python optimization (-O).")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate", action="store_true", help="regenerate weights with SciPy")
    args = parser.parse_args()
    if args.generate:
        generate()
    verify()


if __name__ == "__main__":
    main()
