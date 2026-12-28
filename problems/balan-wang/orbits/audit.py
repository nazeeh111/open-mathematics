"""Independent replay using column Gram matrices and rational quadratic forms.

This checker has no imports from the optimizer or the first checker.
"""

import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import comb, gcd
from pathlib import Path


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


def certify_positive(a):
    """Leading determinants by row operations with positive scaling factors."""
    for k in range(len(a)):
        if a[k][k] <= 0:
            return False
        for i in range(k + 1, len(a)):
            row = [
                a[k][k] * x - a[i][k] * y
                for x, y in zip(a[i][k + 1 :], a[k][k + 1 :], strict=True)
            ]
            g = gcd(*row)
            if g == 0:
                return False
            a[i][k + 1 :] = [x // g for x in row]
    return True


def inner(r, s):
    return sum(x * y for x, y in zip(r, s, strict=True))


def gram(r):
    return [[x * y for y in r] for x in r]


def weighted(a, g, b):
    for i, row in enumerate(g):
        for j, x in enumerate(row):
            a[i][j] += x * b


def bound(block, t, d):
    m = len(block)
    a = [[-t * t if i == j else 0 for j in range(m)] for i in range(m)]
    den = 1
    for r in block:
        f = inner(r, r)
        a = [[x * f for x in row] for row in a]
        weighted(a, gram(r), den * d * d)
        den *= f
    return certify_positive(a)


def test_scores(rows, bracket, d):
    n = len(rows)
    m = len(rows[0])
    lo, hi, w = bracket
    require(
        all(type(x) is int for x in (lo, hi, d)) and 0 < lo < hi and d > 0,
        "integer endpoints",
    )
    require(type(w) is list and all(type(x) is int for x in w), "witness indices")
    seen = 0
    found = False
    for B in combinations(range(n), m):
        A = [rows[i] for i in B]
        require(bound(A, lo, d), f"lower test {B}")
        if list(B) == w:
            found = not bound(A, hi, d)
        seen += 1
    require(seen == comb(n, m) and found, "upper witness")
    return seen


def check(r):
    require(
        type(r) is dict
        and sorted(r)
        == sorted(
            ["format", "rows", "map", "upper", "den", "before", "after", "contacts"]
        )
        and r["format"] == "bw-orbit-v1",
        "header",
    )
    A, G, d, upper = r["rows"], r["map"], r["den"], r["upper"]
    n = len(A)
    m = (n + 1) // 2

    def vector(x):
        return (
            type(x) is list
            and len(x) == m
            and all(type(z) is int for z in x)
            and any(x)
        )

    require(
        n == 2 * m - 1
        and m >= 2
        and type(A) is list
        and type(G) is list
        and len(G) == m
        and all(vector(x) for x in A + G),
        "directions and map",
    )
    C = [[sum(a[i] * G[i][j] for i in range(m)) for j in range(m)] for a in A]
    require(all(any(c) for c in C), "vanishing row")
    require(
        type(upper) is int and upper > 0 and type(d) is int and d > 0, "upper bound"
    )
    H = [[Fraction(0) for _ in range(m)] for _ in range(m)]
    for block, weight, u in r["contacts"]:
        require(
            type(block) is list
            and len(block) == m
            and sorted(set(block)) == block
            and all(type(i) is int and 0 <= i < n for i in block),
            "indices",
        )
        require(type(weight) is int and weight > 0 and vector(u), "contact")
        weighted(H, gram(u), weight * Fraction(upper, d) ** 2)
        for i in block:
            # Project the probe orthogonally onto this one row.
            v = [x * Fraction(inner(u, C[i]), inner(C[i], C[i])) for x in C[i]]
            weighted(H, gram(v), -weight)
    # Successive restrictions of the quadratic form after completing a square.
    for k in range(m):
        p = H[k][k]
        require(p > 0, "contact form")
        for i in range(k + 1, m):
            for j in range(k + 1, m):
                H[i][j] -= H[i][k] * H[k][j] / p
    return test_scores(A, r["before"], d) + test_scores(C, r["after"], d)


def read(path):
    def unique(pairs):
        obj = {}
        for key, v in pairs:
            require(key not in obj, "duplicate field")
            obj[key] = v
        return obj

    return json.loads(path.read_text(), object_pairs_hook=unique)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", type=Path, nargs="+")
    total = 0
    for file in p.parse_args().files:
        count = check(read(file))
        print(file, count, "blocks, dual certificate verified", flush=True)
        total += count
    print(total, "blocks in total")
