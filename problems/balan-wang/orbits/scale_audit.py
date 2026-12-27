"""Independent verification in the measurement coordinates.

Compute the projection using a rational inverse of the full column Gram
matrix. Restrict on the row side. Check the dual test one coordinate at
a time, summing the signed contributions.
"""

import argparse
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path

from audit import certify_positive, inner, read, require


def inverse(H):
    n = len(H)
    R = [
        [Fraction(v) for v in row] + [Fraction(i == j) for j in range(n)]
        for i, row in enumerate(H)
    ]
    for i in range(n):
        v = R[i][i]
        require(v > 0, "singular column Gram matrix")
        R[i] = [x / v for x in R[i]]
        for j in range(n):
            if j != i:
                a = R[j][i]
                R[j] = [y - a * x for x, y in zip(R[i], R[j], strict=True)]
    return [r[n:] for r in R]


def test(rec):
    require(
        type(rec) is dict
        and set(rec) == {"format", "rows", "weights", "contacts", "lo", "hi", "den"}
        and rec["format"] == "bw-scale-v1",
        "header",
    )
    A, w, signals, L, U, D = map(
        rec.__getitem__, ["rows", "weights", "contacts", "lo", "hi", "den"]
    )
    require(type(A) is list and A and type(A[0]) is list, "array")
    n, m = len(A), len(A[0])

    def vector(r):
        return (
            type(r) is list
            and len(r) == m
            and all(type(x) is int for x in r)
            and any(r)
        )

    require(n > m >= 2 and all(map(vector, A)), "directions")
    require(
        type(w) is list and len(w) == n and all(type(t) is int and t > 0 for t in w),
        "weights",
    )
    require(all(type(x) is int for x in [L, U, D]) and 0 < L < U <= D, "endpoints")
    require(type(signals) is list and signals, "witnesses")
    for B, q, x in signals:
        require(
            type(B) is list
            and len(B) == m
            and sorted(set(B)) == B
            and all(type(i) is int and 0 <= i < n for i in B),
            "basis",
        )
        require(type(q) is int and q > 0 and vector(x), "signal")
    for i, a in enumerate(A):
        expr = sum(
            q * inner(x, a) ** 2 * (U**2 - D**2 * int(i in B)) for B, q, x in signals
        )
        require(expr > 0, f"upper side at {i}")
    M = [
        [sum(w[k] * A[k][i] * A[k][j] for k in range(n)) for j in range(m)]
        for i in range(m)
    ]
    P = inverse(M)
    R = [[inner(b, p) for p in P] for b in A]
    F = [
        [
            D**2 * inner(a, r) - (Fraction(L**2, w[i]) if i == j else 0)
            for j, r in enumerate(R)
        ]
        for i, a in enumerate(A)
    ]
    # Congruence by the inverse square-root weights has removed radicals.
    # Clear denominators with one fixed positive multiplier.
    c = lcm(*(z.denominator for r in F for z in r))
    F = [[int(z * c) for z in r] for r in F]
    count = 0
    for B in combinations(range(n), m):
        require(
            certify_positive([[F[i][j] for j in B] for i in B]), f"lower side at {B}"
        )
        count += 1
    return count


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", nargs="+", type=Path)
    total = 0
    for f in p.parse_args().files:
        number = test(read(f))
        print(f, number, "row tests and all strict dual inequalities", flush=True)
        total += number
    print(total, "row tests in total")
