"""Validated continuous receiver placement for the pair of proofs/twins.py.

Run the existence check first. This supplementary proof encloses the trial
data used in the lab, and covers every real angle by interval interpolation.
"""

import json
from fractions import Fraction as F
from math import comb, factorial, isqrt
from pathlib import Path

from twins import CERT, EPS, S, far, minus, norm, pair, read_data

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

ROOT = Path(__file__).resolve().parents[1]
GRID = ROOT / "benchmarks/twins.json"
RADIUS = F(1, 10**7)  # trial-to-true and interpolation combined
TICKS = 128


def interpolate():
    """Coefficient matrix from nodes -3,...,4 to the Bernstein basis on [0,1]."""
    rows = []
    for node in range(-3, 5):
        a = [F(1)]
        for j in range(-3, 5):
            if j == node:
                continue
            d = F(1, node - j)
            a = [(p - j * q) * d for p, q in zip([0] + a, a + [0], strict=True)]
        rows.append([sum(a[i] * F(comb(j, i), comb(7, i)) for i in range(j + 1)) for j in range(8)])
    matrix = list(zip(*rows, strict=True))
    # reproduction of monomials, independently of the product formula
    for l in range(8):
        for i, row in enumerate(matrix):
            assert sum((j - 3) ** l * c for j, c in enumerate(row)) == F(comb(i, l), comb(7, l))
    return matrix


def split(b):
    left = [b[0]]
    right = [b[-1]]
    while len(b) > 1:
        b = [
            tuple((x + y) / 2 for x, y in zip(u, v, strict=True))
            for u, v in zip(b[:-1], b[1:], strict=True)
        ]
        left.append(b[0])
        right.append(b[-1])
    return left, right[::-1]


def mag2(z):
    return z[0] ** 2 + z[1] ** 2


def upper(z):
    return F(isqrt((z.numerator * 10**30) // z.denominator) + 1, 10**15)


def controls(values, start, matrix):
    g = [values[(start + j) % 360] for j in range(-3, 5)]
    return [
        tuple(sum(k * v[i] for k, v in zip(row, g, strict=True)) for i in (0, 1)) for row in matrix
    ]


def real_grid(data, models):
    assert data["first_angles"] == [20, 75, 145, 235] and data["selected"] == 338
    assert data["display_radius"] == RADIUS
    for name, obj in zip(("disk", "rival"), models, strict=True):
        assert len(data[name]) == 360
        for j, vals in enumerate(data[name]):
            assert len(vals) == 2
            err = minus(far(obj, j)[0], pair(vals))
            assert F(norm(err), S) < F(1, 10**12)
    return [(a - b, c - d) for (a, c), (b, d) in zip(data["rival"], data["disk"], strict=True)]


def verify_area(model):
    p, shift, _, _ = model
    r = EPS * 20
    # Green's area formula, after division by pi.
    area = (F(p[2][0], S) - r) ** 2
    for j in range(3, len(p), 2):
        area -= (j // 2) * (F(norm((p[j], p[j + 1])), S) + r) ** 2
    ratio = area / F(16, 25)
    assert ratio > F(10744, 10000)
    return int((ratio - 1) * 10**6)


def verify_bounds():
    # Cauchy derivative bound on a disk of radius one in the angle plane.
    assert F(68, 25) ** 4 * F(68, 25) < 150
    assert (F(68, 25) - F(25, 68)) / 2 < F(6, 5)  # sinh(1)<6/5
    assert F(11, 100) * 64 * 150 < 1100
    # product of grid distances bounded by 4*3*2*1*1*2*3*4
    interp = 1100 * 576 * F(22, 7 * 180) ** 8
    rounding = 2 * F(1, 10**12) * 576 * 2**7 / factorial(7)
    assert interp + rounding + F(3, 10**11) + F(11, 100) * 7000 * EPS < RADIUS


def main():
    verify_bounds()
    data = json.loads(GRID.read_text(), parse_float=F)
    models = read_data(CERT)
    ratio = verify_area(models[1])
    values = real_grid(data, models)
    b = interpolate()
    candidates = [(j * TICKS, TICKS, controls(values, j, b)) for j in range(360)]
    best = F(0)
    leaves = []
    tested = 0
    # Keep a lower bound at every tested left endpoint, independent of truth.
    while candidates:
        i, w, g = candidates.pop()
        tested += 1
        val = upper(mag2(g[0])) - F(1, 10**15) - RADIUS
        if val > best:
            best = val
            index = i
        high = upper(max(map(mag2, g))) + RADIUS
        if high < best:
            continue
        if w == 1:
            leaves.append((i, high))
            continue
        assert w % 2 == 0
        left, right = split(g)
        candidates.extend([(i + w // 2, w // 2, right), (i, w // 2, left)])
    inside = [(i, hi) for i, hi in leaves if hi >= best]
    lo = min(i for i, _ in inside)
    hi = max(i + 1 for i, _ in inside)
    top = max(y for _, y in inside)
    assert F(3376, 10) < F(lo, TICKS) < F(hi, TICKS) < 338
    assert best > F(5388, 10**5) and top - best < F(3, 10**7)
    return dict(
        grid=360,
        subdivisions=TICKS,
        boxes_checked=tested,
        area_gain_lower_millionths=ratio,
        maximizing_degrees=[str(F(lo, TICKS)), str(F(hi, TICKS))],
        suggested_degrees=str(F(index, TICKS)),
        suggested_gap_lower_units_1e9=int(best * 10**9),
        optimal_gap_upper_units_1e9=int(top * 10**9) + 1,
    )


if __name__ == "__main__":
    print(json.dumps(main(), indent=2))
