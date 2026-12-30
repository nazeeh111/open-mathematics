"""Test extrapolation on the literal integer rows of an array.

Method 1 builds the signed minors by Laplace expansion and examines
only blocks with factored signs. Method 2 solves on every block by
cofactors and maximizes the sum norm over all cube corners up to reversal.
In the sum and Euclidean cases a separate dual enumeration uses signs of
the omitted rows. The extension check uses sums of absolute determinants.
"""

import argparse
import json
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def minors(rows):
    n, d = len(rows), len(rows[0])
    prev = {(): 1}
    for k in range(1, d + 1):
        current = {}
        for B in combinations(range(n), k):
            det = 0
            for j, i in enumerate(B):
                det = rows[i][k - 1] * prev[B[:j] + B[j + 1 :]] - det
            current[B] = det
        prev = current
    require(all(prev.values()), "zero maximal minor")
    return prev


def determinant(matrix):
    """Bareiss elimination allowing row interchanges and empty matrices."""
    a = [r[:] for r in matrix]
    d = len(a)
    last = 1
    sign = 1
    for j in range(d):
        i = next((i for i in range(j, d) if a[i][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            sign = -sign
        for u in range(j + 1, d):
            for v in range(j + 1, d):
                q, r = divmod(a[j][j] * a[u][v] - a[u][j] * a[j][v], last)
                require(not r, "Bareiss division")
                a[u][v] = q
        last = a[j][j]
    return sign * last


def direct(rows, B, C):
    A = [rows[i] for i in B]
    d = len(B)
    cof = []
    for i in range(d):
        other = A[:i] + A[i + 1 :]
        cof.append(
            [
                (-1) ** (i + k) * determinant([r[:k] + r[k + 1 :] for r in other])
                for k in range(d)
            ]
        )
    num = [
        [sum(a * b for a, b in zip(rows[j], z, strict=True)) for z in cof] for j in C
    ]
    best = 0
    for mask in range(1 << (d - 1)):
        # The final coordinate is +1.
        value = sum(
            abs(sum(-a if (mask >> k) & 1 else a for k, a in enumerate(r))) for r in num
        )
        best = max(value, best)
    # By duality the Euclidean optimum squared is max ||Z^T eta||^2.
    # This second enumeration uses signs on the omitted rows.
    dual = 0
    for mask in range(1 << (len(C) - 1)):
        val = sum(sum(-a if (mask >> j) & 1 else a for j, a in enumerate(col))**2
                  for col in zip(*num, strict=True))
        dual = max(dual, val)
    labels = [sum(map(abs, col)) for col in zip(*num, strict=True)]
    return determinant(A), best, dual, labels


def extensions(p, n, d):
    """U[J] is the sum of absolute minors over square supersets of J."""
    U = {}
    for B, value in p.items():
        for J in combinations(B, d - 1):
            U[J] = U.get(J, 0) + abs(value)
    require(len(U) == comb(n, d - 1), "level one")
    return U


def exchange(B, i, j):
    return tuple(sorted((set(B) - {i}) | {j}))


def ratio(U, B, i, j, p):
    return Fraction(abs(p[exchange(B, i, j)]), U[tuple(k for k in B if k != i)])


def check(rows):
    require(type(rows) is list and len(rows) >= 4 and type(rows[0]) is list, "matrix")
    n, d = len(rows), len(rows[0])
    require(
        2 <= d <= n - 2
        and all(
            type(r) is list and len(r) == d and all(type(x) is int for x in r)
            for r in rows
        ),
        "integer array and ranks",
    )
    p = minors(rows)
    universe = set(range(n))
    dual = {tuple(sorted(universe - set(B))): w for B, w in p.items()}
    U = extensions(p, n, d)
    W = extensions(dual, n, n - d)
    best = Fraction(0)
    independent = Fraction(0)
    direct_two = factored_two = Fraction(0)
    direct_one = [Fraction(0)] * n
    factored_one = direct_one.copy()
    winner = None
    tests = 0
    count = 0
    for B, det in p.items():
        C = tuple(sorted(universe - set(B)))
        actual, num, dual_value, columns = direct(rows, B, C)
        direct_two = max(direct_two, Fraction(dual_value, det**2))
        for i, a in zip(B, columns, strict=True):
            direct_one[i] = max(direct_one[i], Fraction(a, abs(det)))
        require(actual == det, "determinant comparison")
        independent = max(independent, Fraction(num, abs(actual)))
        z = []
        for j in C:
            z.append(
                [
                    (-1) ** sum(min(i, j) < k < max(i, j) for k in B)
                    * p[exchange(B, i, j)]
                    for i in B
                ]
            )
            # The factors e+1 or d+1 cancel within each frame.
            for i, k in combinations(B, 2):
                ri = Fraction(abs(det), U[tuple(t for t in B if t != i)])
                rk = Fraction(abs(det), U[tuple(t for t in B if t != k)])
                lhs = ri * ratio(U, B, k, j, p) * ratio(W, C, j, i, dual)
                rhs = rk * ratio(U, B, i, j, p) * ratio(W, C, j, k, dual)
                require(lhs == rhs, "reciprocal mean cancellation")
                tests += 1
        if all(
            r[0] * a * z[0][0] * b > 0 for r in z for a, b in zip(r, z[0], strict=True)
        ):
            count += 1
            value = Fraction(sum(abs(a) for r in z for a in r), abs(det))
            colsum = [sum(map(abs, col)) for col in zip(*z, strict=True)]
            factored_two = max(factored_two, Fraction(sum(x*x for x in colsum), det**2))
            for i, a in zip(B, colsum, strict=True):
                factored_one[i] = max(factored_one[i], Fraction(a, abs(det)))
            if value > best:
                best = value
                winner = B
    require(winner is not None and best == independent, "sign test versus cube")
    require(direct_two == factored_two, "dual signs in Euclidean case")
    require(direct_one == factored_one, "single input with a fixed label")
    one = max(direct_one)
    require(tests == comb(n, d) * (n - d) * comb(d, 2), "triple coverage")
    return {
        "rows": n,
        "columns": d,
        "blocks": len(p),
        "admissible": count,
        "corners": len(p) * (1 << (d - 1)),
        "triples": tests,
        "witness": list(winner),
        "euclidean_to_sum_squared": [direct_two.numerator, direct_two.denominator],
        "sum_to_sum": [one.numerator, one.denominator],
        "extrapolation": [best.numerator, best.denominator],
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("inputs", nargs="+", type=Path)
    for path in p.parse_args().inputs:
        print(
            path, json.dumps(check(json.loads(path.read_bytes())["rows"])), flush=True
        )
