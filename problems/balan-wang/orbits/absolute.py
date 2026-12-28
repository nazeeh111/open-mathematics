"""Exhaustive small tests of the one-pivot spectral comparison.

An exact 2x2 bound uses the trace and determinant of |T|^t |T|.
For larger rectangular examples, provide a norm bound using the signed
Schur matrices and test the corresponding absolute Gram form above it.
"""

from fractions import Fraction
from itertools import product

from verify import positive


def check_2():
    count = 0
    equal = 0
    for a, b, c, d in product(range(-8, 9), repeat=4):
        if a * b * c * d >= 0:
            continue
        count += 1
        # A single pivot leaves a scalar on the 2-by-2 example.
        w = abs(a * d - b * c)
        m = min(map(abs, (a, b, c, d)))
        left = w * w - m * m * (a * a + c * c)
        right = w * w - m * m * (b * b + d * d)
        delta = left * right - m**4 * (abs(a * b) + abs(c * d)) ** 2
        if min(left, right, delta) < 0:
            raise ArithmeticError((a, b, c, d))
        equal += int(delta == 0)
    return count, equal


def upper(T, p=1):
    a = [[0] * len(T[0]) for _ in T[0]]
    for row in T:
        for j, x in enumerate(row):
            for k, y in enumerate(row):
                a[j][k] += x * y

    def ok(r):
        return positive(
            [
                [int(i == j) * r * r - z for j, z in enumerate(vals)]
                for i, vals in enumerate(a)
            ]
        )

    lo, hi = 0, 1
    while not ok(hi):
        hi *= 2
    while hi - lo > 1:
        m = (hi + lo) // 2
        if ok(m):
            hi = m
        else:
            lo = m
    return Fraction(hi, p)


def test_entries(T, den=512):
    rows = len(T)
    cols = len(T[0])

    def pivot(i, j):
        p = T[i][j]
        A = [
            [den * (p * T[k][l] - T[k][j] * T[i][l]) for l in range(cols) if l != j]
            for k in range(rows)
            if k != i
        ]
        return upper(A, den * abs(p))

    b = upper([[den * x for x in row] for row in T], den)
    hi = max([b] + [pivot(i, j) for i in range(rows) for j in range(cols) if T[i][j]])

    def bound(q):
        a, d = q.numerator, q.denominator
        return positive(
            [
                [
                    a * a * (i == j) - d * d * sum(abs(r[i] * r[j]) for r in T)
                    for i in range(cols)
                ]
                for j in range(cols)
            ]
        )

    if not bound(hi):
        raise ArithmeticError(T)
    return int(not bound(b))


def samples(reps=100):
    import random

    rng = random.Random(385375)
    for n, m in [(2, 3), (3, 3), (5, 3), (4, 5), (5, 6)]:
        count = 0
        for _ in range(reps):
            T = [[rng.randrange(-5, 6) for _ in range(m)] for _ in range(n)]
            count += test_entries(T)
        print(
            n,
            m,
            count,
            "of",
            reps,
            "needed a pivot at the tested precision",
            flush=True,
        )


if __name__ == "__main__":
    print("2 by 2", check_2(), flush=True)
    samples()
