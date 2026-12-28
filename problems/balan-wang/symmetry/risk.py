"""Compare small-noise mean square coefficients using only integer bounds."""

import json
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

from proof import PI, D, require, sinecos, verify


def det(a):
    # Bareiss elimination on a positive definite principal matrix.
    a = [row.copy() for row in a]
    p = 1
    for k in range(len(a) - 1):
        v = a[k][k]
        require(v > 0, "leading minor")
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                q, r = divmod(v * a[i][j] - a[i][k] * a[k][j], p)
                require(not r, "exact division")
                a[i][j] = q
        p = v
    require(a[-1][-1] > 0, "positive determinant")
    return a[-1][-1]


def risk_cap(rows, m):
    n = 2 * m - 1
    require(
        type(rows) is list
        and len(rows) == n
        and all(
            type(r) is list
            and len(r) == m
            and all(type(x) is int for x in r)
            and any(r)
            for r in rows
        ),
        "integer rows",
    )
    C = max(sum(x * x for x in row) for row in rows)
    gram = [[sum(v[i] * v[j] for v in rows) for j in range(m)] for i in range(m)]
    denominator = det(gram)
    trace = sum(
        det(
            [
                [x for j, x in enumerate(row) if j != k]
                for i, row in enumerate(gram)
                if i != k
            ]
        )
        for k in range(m)
    )
    # Each row norm squared is bounded by C before normalization.
    return Q(C * trace, m * denominator)


def risk_floor(m, eta):
    n = 2 * m - 1
    p = [sinecos(PI * abs(m - 1 - 2 * i) / (2 * n))[1] for i in range(m)]
    b = Q(1)
    for c in p:
        require(c.a > 0, "positive cosine")
        b *= Q(D, 2 * c.a)
    b *= max(Q(2 * c.b, D) for c in p)
    z = (1 / eta**2 - 1) / 2
    hi = 10**24
    root = Q(1 + isqrt((hi * hi * b * z) // 1), hi)
    a = n * (b + z + root)
    require(0 < a < Q(n, m), "frame upper condition")
    return (1 / a + (m - 1) ** 2 / (n - a)) / m


def compare(m, root=Path(__file__).parent):
    require(m in (11, 12, 13, 14), "rank")
    k = Q(999, 1000)
    rec = json.loads((root / f"orders/order-{2 * m - 1}.json").read_text())
    _, kind, target, other = verify(m, rec)
    require(
        kind == "consecutive" and other < (target * k) ** 2,
        "separate every other class",
    )
    rec = json.loads((root / f"arrays/m{m}.json").read_text())
    require(rec["m"] == m, "array dimension")
    lo = risk_floor(m, k)
    hi = risk_cap(rec["rows"], m)
    require(lo > 2 * hi, "risk ratio")
    return (lo * 10000) // 1, -((-hi * 10000) // 1), (1000 * lo / hi) // 1


if __name__ == "__main__":
    for m in range(11, 15):
        a, b, c = compare(m)
        print(
            f"m={m}  competing coefficient >= {a}/10000  two-circle coefficient <= {b}/10000  ratio >= {c}/1000"
        )
