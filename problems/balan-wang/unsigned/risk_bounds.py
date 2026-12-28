"""Finite-noise constants for two seven-row designs, by integer enclosures."""

from fractions import Fraction
from itertools import combinations
from endpoint import (
    SCALE,
    Interval,
    interval,
    mm,
    inv,
    transpose,
    check_pd,
    det,
    need,
    sqrt,
    solve,
    prior,
    certify,
    center,
    data,
    minus,
    interval_units,
    risk,
)


def pi_interval():
    # Machin's identity. Odd partial sums bound arctan from above.
    def arctan(q):
        upper = sum(
            Fraction((-1) ** h, (2 * h + 1) * q ** (2 * h + 1)) for h in range(25)
        )
        return upper - Fraction(1, 51 * q**51), upper

    a, b = arctan(5)
    c, d = arctan(239)
    return Interval(
        ((16 * a - 4 * d) * SCALE) // 1, 1 + ((16 * b - 4 * c) * SCALE) // 1
    )


def principal(M, J):
    return [[M[i][j] for j in J] for i in J]


def scale(C, a):
    return [[interval(x) * a for x in row] for row in C]


def gram_data(C, H, s):
    U = inv(mm(transpose(C), C))
    check_pd(minus(scale(H, 1 / interval(s)), U))  # A^T A strictly above the identity
    R = mm(mm(C, scale(H, 1 / interval(s))), transpose(C))
    W = mm(C, U)
    I = [[int(i == j) for j in range(7)] for i in range(7)]
    T = minus(I, mm(W, transpose(C)))
    L = mm(mm(W, scale(inv(H), s)), transpose(W))
    return R, T, L


def coeffs(C, H, s):
    pi = pi_interval()
    R, T, L = gram_data(C, H, s)

    def norm_sq(J):
        small = principal(T, J)
        need(det(small).lo > 0, "positive principal determinant")
        tr = sum(solve(small, row)[i] for i, row in enumerate(principal(L, J)))
        z = 1 + 2 * sqrt(tr)
        return z * z

    def volume(J):
        return sqrt(det(principal(R, J)) * det(principal(T, J)))

    def L_single(u):
        z = sqrt((1 - u) / u)
        return 2 * (-1 + 3 * z + 2 * z * z * z + 2 / (u * sqrt(u))) / (3 * sqrt(2 * pi))

    single = [norm_sq([i]) for i in range(7)]
    maximum = Interval(max(z.lo for z in single), max(z.hi for z in single))
    fourth = maximum * maximum
    fifth = interval(0)
    cubic = interval(0)
    for i in range(7):
        v = volume([i])
        fifth += 4 * single[i] / (3 * pi * v * v * v)
        cubic += L[i][i] * L_single(T[i][i]) / (2 * pi * sqrt(R[i][i]))
    for i, j in combinations(range(7), 2):
        b = Interval(max(single[i].lo, single[j].lo), max(single[i].hi, single[j].hi))
        v = sqrt(det(principal(R, [i, j])) * T[i][i] * T[j][j])
        fourth += 4 * (single[i] + single[j] + b) / (pi * v)
    for r in [2, 3]:
        for J in combinations(range(7), r):
            add = (norm_sq(J) + maximum) / volume(J)
            if r == 2:
                fourth += add
            else:
                fifth += add
    return risk(C, H, interval(s)), cubic, 63 * fourth / 16, 209 * fifth / 32


def run():
    C, Z = data()
    H, s = certify(C, Z, *center(C, Z))
    A = prior()[0]
    one = [[interval(int(i == j)) for j in range(4)] for i in range(4)]
    vals = [coeffs(C, H, s), coeffs(A, one, 1)]
    for (j, c, u, v), name, base, third in zip(
        vals,
        ["minimum ratio", "maximum score"],
        [599506, 583227],
        [1391766, 1353237],
        strict=True,
    ):
        need(
            interval_units(j, 6)[0] == base and interval_units(c, 6)[0] == third,
            "reported coefficients",
        )
        need(u.hi < 15000 * SCALE and v.hi < 250000 * SCALE, "error constants")
        print(
            name,
            "J and cubic (units 10^-6)",
            interval_units(j, 6),
            interval_units(c, 6),
            "fourth and fifth below",
            1 + u.hi // SCALE,
            1 + v.hi // SCALE,
        )
    need(vals[0][1].lo > vals[1][1].hi, "cubic order")
    sigma = Fraction(7, 10000)
    gap = Fraction(599506 - 583228, 10**6) - 2 * (15000 + 250000 * sigma) * sigma**2
    need(gap > Fraction(1, 1000), "risk gap")
    print("At 0 < sigma <= 7/10000 the normalized risk gap exceeds", gap)
    return vals


if __name__ == "__main__":
    run()
