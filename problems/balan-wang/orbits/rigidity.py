"""Quantitative upper bound on the relative eigenvalue spread of any better metric.

Run this after the main interval verification. Only integers are used.
"""

import argparse
from math import isqrt
from pathlib import Path

import verify


def action(x):
    """Columns D x for the integral basis of symmetric trace-zero matrices."""
    d = len(x)
    indices = []
    for i in range(d - 1):
        y = [0] * d
        y[i], y[-1] = x[i], -x[-1]
        indices.append(y)
    for i in range(d):
        for j in range(i):
            y = [0] * d
            y[i], y[j] = x[j], x[i]
            indices.append(y)
    return indices


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def lower_form(record, precision):
    C = verify.multiply(record["rows"], record["map"])
    n, m = len(C), len(C[0])
    D = m * (m + 1) // 2 - 1
    mass = sum(w * dot(x, x) for _, w, x in record["contacts"])
    # Basis Gram matrix for the squared Frobenius norm.
    gram = [
        [2 if i == j else int(max(i, j) < m - 1) for j in range(D)] for i in range(D)
    ]
    # Round entries towards minus infinity. A row-sum correction on
    # the diagonal controls either sign of a coordinate product.
    mat = [[-n * D if i == j else 0 for j in range(D)] for i in range(D)]
    for k, row in enumerate(C):
        N = dot(row, row)
        weight = sum(w * dot(row, x) ** 2 for B, w, x in record["contacts"] if k in B)
        cols = action(row)
        along = [dot(row, c) for c in cols]
        for i, v in enumerate(cols):
            for j, u in enumerate(cols):
                a = N * dot(v, u) - along[i] * along[j]
                mat[i][j] += (precision * weight * a) // (mass * N**3)
    return mat, gram


def bound(r):
    m = len(r["map"])
    precision = 1 << 100
    lo = max(r["before"][0], r["after"][0])
    hi = r["upper"]
    mat, gram = lower_form(r, precision)
    for step in range(60):
        f = (m + 1) << step
        # Certify g > (lo/den)^2 / f.
        delta = [
            [
                a * r["den"] ** 2 * f - precision * lo**2 * b
                for a, b in zip(x, y, strict=True)
            ]
            for x, y in zip(mat, gram, strict=True)
        ]
        if verify.positive(delta):
            # Strictly upward rounding to an absolute resolution of 10^-9.
            return isqrt(10**18 * 2 * f * (hi**2 - lo**2) // lo**2) + 1, 10**9, f
    raise ArithmeticError("insufficient rigidity or precision")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", type=Path, nargs="+")
    for file in p.parse_args().files:
        r = verify.read(file)
        verify.verify(r)
        gap, den, factor = bound(r)
        print(
            file, f"relative gap < {gap}/{den}, denominator factor {factor}", flush=True
        )
