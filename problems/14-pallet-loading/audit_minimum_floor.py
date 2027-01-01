"""Compare the five floors with exact minimization by affine pieces."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt

import least_waste as api

if not __debug__:
    raise RuntimeError("Enable Python assertions for this audit")


# Oracle. A wall profile is represented by its largest i for each j.
def profile(S, Z):
    a, b = Z
    return tuple((S - b * j) // a for j in range(1 + S // b))


def wall(F, Z):
    a, b = Z
    return max(i * a + j * b for j, i in enumerate(F))


def extreme(F, Z, left):
    best = wall(F, Z)
    J = [j for j, i in enumerate(F) if i * Z[0] + j * Z[1] == best]
    j = J[0 if left else -1]
    return F[j], j, len(J)


@lru_cache(None)
def interval(F):
    lo, hi = Fraction(0), Fraction(F[0] + 1)
    # Strict comparison to the first excluded pair at every slope.
    for j, i in enumerate(F):
        for jj, ii in enumerate(F + (-1,)):
            if j < jj:
                lo = max(lo, Fraction(i - ii - 1, jj - j))
            if j > jj:
                hi = min(hi, Fraction(i - ii - 1, jj - j))
    return lo, hi


def plus(C, P, s, t):
    return tuple(s * x + t * y for x, y in zip(C, P))


def det(A, B):
    return A[0] * B[1] - A[1] * B[0]


def code(F, G, Z):
    X, Y = Z
    A, B = wall(F, Z), wall(G, Z)
    return A * B, X * Y


def mix(F, G, C, P):
    # Extract from three common-scale areas without using the expansion.
    return tuple(
        p - q - r
        for p, q, r in zip(code(F, G, plus(C, P, 1, 1)), code(F, G, C), code(F, G, P))
    )


def val(U, n):
    return U[0] - n * U[1]


def exact_grid(z, grids):
    W, H, a, b, n = z
    count = 0
    all_boxes = []
    for x, y, u, v, i, j in grids:
        assert sorted((u, v)) == sorted((a, b))
        X, Y = x + u * i, y + v * j
        assert 0 <= x < X <= W and 0 <= y < Y <= H
        assert all(x >= R or X <= l or y >= U or Y <= d for l, d, R, U in all_boxes)
        all_boxes.append((x, y, X, Y))
        count += i * j
    assert count == n


def check():
    cnt = Counter()
    for d in range(1, 8):
        for c in range(1, d + 1):
            if gcd(c, d) != 1:
                continue
            C = c, d
            q = pow(d, -1, c) if c > 1 else 1
            p = (d * q - 1) // c
            R = (c - q, d - p)
            ws = sorted({profile(i, C) for i in range(d, 2 * c * d + 1)})
            for r, F in enumerate(ws):
                for G in ws[: r + 1]:
                    lo = max(interval(F)[0], interval(G)[0])
                    hi = min(interval(F)[1], interval(G)[1])
                    if lo * q < p or hi * R[0] > R[1]:
                        continue
                    cnt["classes"] += 1
                    cc = code(F, G, C)
                    z, coeff = [], [cc]
                    raw = cc[0] // cc[1]
                    # Compare to continuous minimization of ik/x+(il+jk)+jl*x.
                    for left, x in ((True, lo), (False, hi)):
                        E = x.denominator, x.numerator
                        ee, ce = code(F, G, E), mix(F, G, C, E)
                        coeff.extend((ee, ce))
                        z.append((E, ee, ce))
                        raw = min(raw, ee[0] // ee[1])
                        i, j, _ = extreme(F, C, left)
                        k, l, _ = extreme(G, C, left)
                        if (
                            j * l
                            and min(x, Fraction(d, c)) ** 2
                            <= Fraction(i * k, j * l)
                            <= max(x, Fraction(d, c)) ** 2
                        ):
                            # The stationary value is il+jk+2*sqrt(ikjl).
                            raw = min(raw, i * l + j * k + isqrt(4 * i * j * k * l))
                            cnt["stationary points"] += 1
                    mar = min(a // b for a, b in coeff)
                    assert mar == raw
                    A, B = wall(F, C), wall(G, C)
                    n = mar + 1
                    test = api.reduce(A, B, c, d, n)
                    assert test.center == (A, B, c, d, n)
                    assert [Fraction(E.b, E.a) for E in test.endpoints] == [lo, hi]
                    value, eq = test.minimum_floor()
                    assert value == mar and eq.waste < 0
                    assert (
                        profile(eq.W, (eq.a, eq.b)) == F
                        and profile(eq.H, (eq.a, eq.b)) == G
                    )
                    assert gcd(eq.a, eq.b) == 1 and eq.W * eq.H // (eq.a * eq.b) == mar
                    assert api.reduce(A, B, c, d, mar).negative() is None
                    if val(cc, n) < 0:
                        V = C
                    else:
                        E, ee, ce = next(
                            a for a in z if min(val(a[1], n), val(a[2], n)) < 0
                        )
                        t = val(cc, n) + max(0, val(ce, n)) + 1
                        V = plus(C, E, 1, t)
                    assert gcd(*V) == 1
                    a, b = code(F, G, V)
                    assert a // b == mar
                    cnt["primitive rounded minimizers"] += 1
                    if mar < min(a // b for a, b in (coeff[0], coeff[1], coeff[3])):
                        cnt["mixed strictly needed"] += 1
    print("Against algebraic ratio minimization", dict(cnt))
    z = api.reduce(14, 30, 4, 5, 21)
    assert z.center == z.original and z.coefficients == (0, -1, 0, 15, 12)
    assert api.board(z.center, (5, 6)) == (17, 37, 5, 6, 21)
    y = api.reduce(17, 37, 5, 6, 20)
    assert y.center == (14, 30, 4, 5, 20)
    grids = [(0, 0, 4, 5, 1, 6), (4, 0, 5, 4, 2, 7)]
    exact_grid(y.center, grids)
    exact_grid(y.original, y.lift(grids))
    Z = api.reduce(11, 23, 3, 4, 21)
    assert Z.minimum_floor()[0] == 21
    assert Z.negative() is None and Z.excluded and Z.coefficients == (1, -1, 0, 14, 10)
    print(
        "The 14 by 30 instance needs a mixed term to lower the bound from 21 to 20. Two grids attain 20."
    )


if __name__ == "__main__":
    check()
