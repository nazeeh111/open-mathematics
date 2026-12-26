"""Verify bounds in the channel field without any determinant sign hypothesis.

Round sensor lengths upwards for the lower bound and downwards for the
upper bound. Use integer Schur tests and rational solves on the unresolved
blocks. This file imports neither the optimizer nor the other checkers.
"""

import argparse
import json
from fractions import Fraction
from itertools import combinations, product
from math import comb, isqrt, lcm
from pathlib import Path


def check(ok, name):
    if not ok:
        raise ValueError(name)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def rational_inverse(rows, h):
    """Integer U and positive d with rows * U = d diag(h), via Gauss-Jordan."""
    m = len(rows)
    mat = [
        list(map(Fraction, r)) + [Fraction(h[i] if i == j else 0) for j in range(m)]
        for i, r in enumerate(rows)
    ]
    for i in range(m):
        j = max(range(i, m), key=lambda j: abs(mat[j][i]))
        mat[i], mat[j] = mat[j], mat[i]
        q = mat[i][i]
        check(q != 0, "singular input")
        mat[i] = [v / q for v in mat[i]]
        for k in range(m):
            if k != i:
                mat[k] = [
                    a - mat[k][i] * b for a, b in zip(mat[k], mat[i], strict=True)
                ]
    d = lcm(*(p.denominator for r in mat for p in r[m:]))
    return [[int(p * d) for p in r[m:]] for r in mat], d


def gram_screen(rows, h, scale, lo, den):
    """Return a lower approximation to the weakened shifted row Gram."""
    n, m = len(rows), len(rows[0])
    b = 1 << 70
    subtract = (m * lo * lo * b + den * den - 1) // (den * den)
    return [
        [
            b * scale * scale * dot(r, s) // (h[i] * h[j])
            - (n + subtract if i == j else 0)
            for j, s in enumerate(rows)
        ]
        for i, r in enumerate(rows)
    ]


def scan(g, m, final):
    n = len(g)
    counts = [0, 0]

    def retry(head, first, left):
        for suffix in combinations(range(first, n), left):
            final(head + suffix)
            counts[1] += 1

    def step(prefix, matrix, first, left):
        length = len(matrix)
        if left == 2:
            for i, j in combinations(range(length), 2):
                a = matrix[i][i]
                if a > 0 and a * matrix[j][j] > matrix[i][j] ** 2:
                    counts[0] += 1
                else:
                    retry(prefix + (first + i, first + j), n, 0)
            return
        for i in range(length - left + 1):
            a = matrix[i]
            head = prefix + (first + i,)
            if a[i] <= 0:
                retry(head, first + i + 1, left - 1)
            else:
                sub = [
                    [
                        matrix[j][k]
                        + (-a[j] * a[k]) // a[i]
                        - (length - 1 - i if j == k else 0)
                        for k in range(i + 1, length)
                    ]
                    for j in range(i + 1, length)
                ]
                step(head, sub, first + i + 1, left - 1)

    step((), g, 0, m)
    check(sum(counts) == comb(n, m), "scan count")
    return counts


def verify(record):
    x = record["rows"]
    check(type(x) is list and len(x) >= 3 and type(x[0]) is list, "array")
    n, m = len(x), len(x[0])
    check(
        2 <= m < n
        and all(
            type(r) is list
            and len(r) == m
            and any(r)
            and all(type(z) is int for z in r)
            for r in x
        ),
        "directions",
    )
    cert = record["channel"]
    a, b, d = cert["lo"], cert["hi"], cert["den"]
    B, v = cert["witness"], cert["signs"]
    check(all(type(z) is int for z in (a, b, d)) and 0 < a < b and d > 0, "bracket")
    check(
        type(B) is list
        and len(B) == m
        and all(type(i) is int and 0 <= i < n for i in B)
        and sorted(set(B)) == B,
        "witness",
    )
    check(
        type(v) is list
        and len(v) == m
        and all(type(z) is int and abs(z) == 1 for z in v),
        "signs",
    )
    scale = d * 10**20
    r = [dot(row, row) * scale * scale for row in x]
    upper = [1 + isqrt(q - 1) for q in r]
    lower = [isqrt(q) for q in r]
    mat, z = rational_inverse([x[i] for i in B], [lower[i] for i in B])
    check(b * b * sum(dot(t, v) ** 2 for t in mat) > (z * d * scale) ** 2, "upper")
    full = 0

    def check_block(B):
        nonlocal full
        mat, z = rational_inverse([x[i] for i in B], [upper[i] for i in B])
        cap = (z * d * scale) ** 2
        cols = list(zip(*mat, strict=True))
        if a * a * sum(abs(dot(u, w)) for u in cols for w in cols) <= cap:
            return
        full += 1
        for tail in product([-1, 1], repeat=m - 1):
            check(a * a * sum(dot(t, (1,) + tail) ** 2 for t in mat) <= cap, "lower")

    easy, rest = scan(gram_screen(x, upper, scale, a, d), m, check_block)
    return f"{a}/{d} <= tau_inf < {b}/{d}. {easy} spectral, {rest - full} absolute sums, {full} all signs."


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("paths", type=Path, nargs="+")
    for f in p.parse_args().paths:
        print(f, verify(json.loads(f.read_text())), flush=True)
