"""Uniform integer check of all blocks in the dimension-five example.

Over Z[sqrt(3)][t], an element is a coefficient list [(a_i,b_i)] for
sum of (a_i + b_i sqrt(3)) t^i. No floating-point arithmetic.
"""

import argparse
from functools import lru_cache
from itertools import combinations, product

UNIT = 102400
ONE = ((1, 0),)
ZERO = ()


def check(ok, label):
    if not ok:
        raise ArithmeticError(label)


def add(p, q):
    if len(p) < len(q):
        p, q = q, p
    return tuple((p[i][0] + a, p[i][1] + b) for i, (a, b) in enumerate(q)) + p[len(q) :]


def scale(p, s):
    return tuple((s * a, s * b) for a, b in p)


def times(p, q):
    if not p or not q:
        return ZERO
    out = [[0, 0] for _ in range(len(p) + len(q) - 1)]
    for i, (a, b) in enumerate(p):
        for j, (c, d) in enumerate(q):
            out[i + j][0] += a * c + 3 * b * d
            out[i + j][1] += a * d + b * c
    return tuple((a, b) for a, b in out)


def rows():
    out = []
    for j in range(3):
        out.append(tuple(scale(ONE, UNIT) if i == j + 2 else ZERO for i in range(5)))
    for (x, y), q in zip(
        [(2, 0), (-1, 1), (-1, -1)],
        [(100, 100, -200), (100, -200, 100), (204, -99, -105)],
        strict=True,
    ):
        for s in (1, -1):
            a = ((x * UNIT // 2, 0), (0, -s * y * UNIT // 2))
            b = ((0, y * UNIT // 2), (s * x * UNIT // 2, 0))
            out.append((a, b) + tuple(((s * v, 0), (0, -9 * UNIT // 16)) for v in q))
    return out


@lru_cache(None)
def det(A):
    if not A:
        return ONE
    ans = ZERO
    for j, c in enumerate(A[0]):
        if c:
            minor = tuple(r[:j] + r[j + 1 :] for r in A[1:])
            ans = add(ans, scale(times(c, det(minor)), (-1) ** j))
    return ans


def positive(a, b):
    """Strict sign of a + b sqrt(3), by squaring opposite signs."""
    if a >= 0:
        return (a > 0 or b > 0) if b >= 0 else a * a > 3 * b * b
    return b > 0 and 3 * b * b > a * a


def positive_on(p, N):
    # Divide by the lowest power of t. Bound the tail using sqrt(3)<2.
    while p and p[0] == (0, 0):
        p = p[1:]
    if not p:
        return False
    d = len(p) - 1
    a, b = p[0]
    error = sum(
        (abs(c) + 2 * abs(e)) * N ** (d - i) for i, (c, e) in enumerate(p[1:], 1)
    )
    return positive(a * N**d - error, b * N**d)


def verify(N):
    check(type(N) is int and N >= 1000, "N must be at least 1000")
    # d_i(t)^2 <= 1 + .008^2 + (1 + (27/16)^2) / N^2 < 1.001^2.
    check(
        (1001**2 - 1000**2 - 8**2) * 256 * N * N > (256 + 27**2) * 1000**2, "row bound"
    )
    count = singular = 0
    R = rows()
    for B in combinations(range(9), 5):
        A = tuple(R[j] for j in B)
        D = det(A)
        if not D or D[0] == (0, 0):
            singular += 1
        base = scale(times(D, D), 100000**2)
        cof = [
            [
                scale(
                    det(tuple(r[:k] + r[k + 1 :] for r in A[:j] + A[j + 1 :])),
                    (-1) ** (j + k),
                )
                for j in range(5)
            ]
            for k in range(5)
        ]
        for tail in product((1, -1), repeat=4):
            s = (1,) + tail
            value = ZERO
            for row in cof:
                z = ZERO
                for sign, a in zip(s, row, strict=True):
                    z = add(z, scale(a, sign))
                value = add(value, times(z, z))
            poly = add(
                base, ((0, 0), (0, 0)) + scale(value, -((99 * 1001 * UNIT) ** 2))
            )
            check(positive_on(poly, N), f"bound failed at {B}, {s}")
            count += 1
    check(count == 2016 and singular == 9, "case count")
    return f"{count} strict bounds, 126 blocks, {singular} singular at zero, 0<t<=1/{N}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--denominator", type=int, default=10**6)
    print(verify(parser.parse_args().denominator))
