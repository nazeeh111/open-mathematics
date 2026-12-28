"""Bound the risk of the harmonic array by the same interval calculation.

Here u = 2 cos(pi/7) is the positive root above 9/5 of
u^3 - u^2 - 2u + 1. Use the recurrence of exp(i pi/7).
"""

from fractions import Fraction
from itertools import combinations

from endpoint import (
    SCALE,
    Interval,
    interval,
    interval_units,
    mm,
    transpose,
    need,
    sqrt,
    det,
)
from risk_bounds import coeffs
from endpoint import check_pd, prior


def harmonic():
    def poly(a):
        return a**3 - a**2 - 2 * a + 1

    a, b = Fraction(9, 5), Fraction(2)
    need(poly(a) < 0 < poly(b), "root signs")
    for _ in range(210):
        c = (a + b) / 2
        if poly(c) < 0:
            a = c
        else:
            b = c
    need(poly(a) < 0 < poly(b), "root isolation")
    u = Interval(a * SCALE // 1, 1 + b * SCALE // 1)
    c = u / 2
    s = sqrt(1 - c * c)
    t = sqrt(interval(2))
    x, y = interval(1), interval(0)
    vals = []
    for _ in range(19):
        vals.append((x / t, y / t))
        x, y = x * c - y * s, x * s + y * c
    A = [[vals[j][0], vals[3 * j][0], vals[j][1], vals[3 * j][1]] for j in range(7)]
    for idx in combinations(range(7), 4):
        need(abs(det([A[i] for i in idx])).lo > 0, "full spark")
    for i, row in enumerate(mm(transpose(A), A)):
        for j, v in enumerate(row):
            need(v.lo <= 7 * SCALE * (i == j) // 4 <= v.hi, "tightness consistency")
    return A


def check_score(A):
    # Bound strictly from below by all positive Gram shifts and
    # strictly from above by one negative determinant at the next shift.
    low, high = 148052558062, 148052558063
    d = 10**12

    def shift(B, t):
        G = mm(transpose(B), B)
        return [
            [d * d * v - t * t * (i == j) for j, v in enumerate(row)]
            for i, row in enumerate(G)
        ]

    for idx in combinations(range(7), 4):
        check_pd(shift([A[i] for i in idx], low))
    need(det(shift(A[:4], high)).hi < 0, "upper score witness")
    print("harmonic score strictly between", low, "and", high, "in units 10^-12")


def main():
    A = harmonic()
    check_score(A)
    volumes = {
        frozenset(I): abs(det([A[i] for i in I])) for I in combinations(range(7), 4)
    }
    ratios = [
        a / b for I, a in volumes.items() for J, b in volumes.items() if len(I & J) == 3
    ]
    k = Interval(max(z.lo for z in ratios), max(z.hi for z in ratios))
    need(
        len(ratios) == 420 and interval_units(k, 8) == (404891733, 404891734),
        "exchange ratios",
    )
    print("Harmonic ratio in units 10^-8", interval_units(k, 8))
    H = [[interval(int(i == j)) for i in range(4)] for j in range(4)]
    j, c, u, v = coeffs(A, H, 1)
    need(j.lo * 7 <= 4 * SCALE <= j.hi * 7, "leading term consistency")
    need(interval_units(c, 8) == (122602018, 122602019), "harmonic cubic")
    need(u.hi < 13400 * SCALE and v.hi < 380000 * SCALE, "harmonic remainder")
    print(
        "Harmonic cubic in units 10^-8",
        interval_units(c, 8),
        "fourth and fifth below",
        1 + u.hi // SCALE,
        1 + v.hi // SCALE,
    )
    # Use only the weaker upper bounds also stated in the main text.
    omega, cubic, a, b = coeffs(prior()[0], H, 1)
    need(
        omega.lo * 10**6 > 583227 * SCALE
        and a.hi < 15000 * SCALE
        and b.hi < 250000 * SCALE,
        "comparison coefficients",
    )
    need(cubic.lo > c.hi, "cubic order")
    t = Fraction(6, 10000)
    gap = Fraction(583227, 10**6) - Fraction(4, 7) - (28400 + 630000 * t) * t * t
    need(gap > Fraction(1, 1000), "risk comparison")
    print("At 0 < sigma <= 6/10000 the normalized risk gap exceeds", gap)


if __name__ == "__main__":
    main()
