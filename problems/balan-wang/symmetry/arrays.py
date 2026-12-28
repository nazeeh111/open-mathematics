"""Produce integer sensing directions and check their worst-case lower bounds.

For each row v the actual sensor is v/||v||_2.  The tables concern the exact
direction after this normalization. No floating point or eigensolver is used.
"""

import argparse
import json
import sys
from fractions import Fraction as F
from pathlib import Path

from ell_bound import lower

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "elliptic"))
from finite import normalized, raw, rounded, sqrt
from rate import D, q, require

DIMS = (11, 12, 13, 14, 16, 17, 18)
FLOOR = {11: 1726893383, 12: 769654806, 13: 351675971, 14: 160337232, 16: 32615796}


def elliptic(m):
    # Constant factors in finite.raw cancel under column normalization.
    # Distinct frequencies give orthogonal real columns on the full grid.
    cols = []
    for col in zip(*raw(m, F(4, 5)), strict=True):
        size = sqrt(sum(a * a for a in col))
        cols.append([a / size for a in col])
    return normalized(list(zip(*cols, strict=True))[:-1])


def paley(m):
    # Triangular real coordinates with row order 0,...,36. Each leading
    # block through rank 19 is invertible by the prime Fourier theorem.
    c = q(1) / sqrt(37)
    squares = {i * i % 37 for i in range(1, 37)}
    a = [[q(0) for j in range(19)] for i in range(37)]
    for j in range(19):
        for i in range(j, 37):
            x = q(1) if i == j else (c if (i - j) % 37 in squares else -c)
            x -= sum(a[i][k] * a[j][k] for k in range(j))
            a[i][j] = sqrt(x) if i == j else x / a[j][j]
    d = 19 - m
    return normalized([row[d:] for row in a[d : d + 2 * m - 1]])


def reference(m):
    require(type(m) is int and m in DIMS, "unsupported dimension")
    if m in FLOOR:
        # The floor from the finite max-product computation is rounded
        # downward before any factor sqrt(2) for an even dimension.
        y = F(FLOOR[m], 10**13)
        if m % 2 == 0:
            y *= F(1414213562373, 10**12)
        require(1414213562373**2 < 2 * 10**24, "square root")
        return elliptic(m), y, "two-circle"
    # From the exact certificate orbits/paley_opt.py 37 in the study.
    return paley(m), F(4473894, 10**12), "projected Paley"


def certified(m, rows, exact, low):
    require(type(rows) is list and len(rows) == 2 * m - 1, "number of rows")
    require(
        all(
            type(r) is list
            and len(r) == m
            and all(type(x) is int for x in r)
            and any(r)
            for r in rows
        ),
        "expected nonzero integer rows",
    )
    target = normalized([[q(x) for x in row] for row in rows])
    err = max(
        max(abs(z.a), abs(z.b))
        for u, v in zip(exact, target, strict=True)
        for z in (x - y for x, y in zip(u, v, strict=True))
    )
    den = 10**15
    lo = ((low - F(m * err, D)) * den) // 1
    require(lo > 0, "rounding error consumes the reference guarantee")
    return lo, den


def run(m, path, make=False, recalculate=True):
    if m in FLOOR and recalculate:
        lo, d = lower(m)
        require(d == 10**13 and lo >= FLOOR[m], "elliptic grid lower reference")
    exact, low, kind = reference(m)
    if make and not path.exists():
        rows = rounded(exact, places=20)
        a, b = certified(m, rows, exact, low)
        obj = dict(m=m, design=kind, rows=rows, lo=a, den=b)
        with path.open("x") as out:
            out.write(json.dumps(obj, indent=2) + "\n")
    data = json.loads(path.read_bytes())
    require(
        type(data) is dict
        and set(data) == {"m", "design", "rows", "lo", "den"}
        and type(data["m"]) is int
        and data["m"] == m
        and data["design"] == kind,
        "array metadata",
    )
    a, b = certified(m, data["rows"], exact, low)
    require(
        type(data["lo"]) is int
        and type(data["den"]) is int
        and (a, b) == (data["lo"], data["den"]),
        "lower endpoint",
    )
    # Compare with the relevant upper endpoint in Theorem 6.
    if m in (11, 12, 13, 14):
        from proof import consecutive

        upper = F(consecutive(m)[1], 10**13)
    else:
        upper = F(445, 10**8)
    require(F(a, b) > upper, "does not separate the designs")
    return f"m={m} {kind}  omega >= {a}/{b}  symmetric upper {upper}"


if __name__ == "__main__":
    pa = argparse.ArgumentParser(description=__doc__)
    pa.add_argument("--output", type=Path, default=Path(__file__).with_name("arrays"))
    pa.add_argument(
        "--make", action="store_true", help="create missing records, never overwrite"
    )
    pa.add_argument("--dimensions", nargs="+", type=int, choices=DIMS, default=DIMS)
    a = pa.parse_args()
    if a.make:
        a.output.mkdir(exist_ok=True, parents=True)
    for m in a.dimensions:
        print(run(m, a.output / f"m{m}.json", a.make), flush=True)
