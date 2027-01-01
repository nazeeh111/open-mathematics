"""Exact inequalities in the two-band scalar power experiment.

This checker uses the rational function of radial moments, exact summation
of its partial fractions and signed Taylor bounds. No numerical PDE solver
or sampled current grid is used as a substitute for the analytic lower bound.
"""

import json
from fractions import Fraction as F
from math import comb, factorial, prod

if not __debug__:
    raise RuntimeError("verification requires assertions")


def coeff(j, N):
    # Residues at z = -j-b in the Mellin integral.
    return [
        prod(F(b + j + k, k) for k in range(1, N))
        * (j + b)
        * prod(F(j + k, k - b) for k in range(1, N + 1) if k != b)
        for b in range(1, N + 1)
    ]


def moment(j, N, z):
    return prod(F(k - z, k) for k in range(1, N)) * prod(
        F(j + k, j + k + z) for k in range(1, N + 1)
    )


def polynomials():
    count = 0
    for N in range(2, 10):
        for j in range(1, N):
            P = coeff(j, N)
            assert P[0] == (j + 1) * comb(N + j, j + 1) ** 2
            assert (
                sum(a * b / (i + l + j + 1) for i, a in enumerate(P) for l, b in enumerate(P))
                == P[0]
            )
            for z in range(3 * N + 1):
                value = sum(a / (j + i + 1 + z) for i, a in enumerate(P))
                assert value == moment(j, N, z)
                if z < N:
                    assert value == int(z == 0)
                count += 1
    return count


def atan(d, n):
    return sum(F((-1) ** j, (2 * j + 1) * d ** (2 * j + 1)) for j in range(n))


def series(x, sine, n):
    assert 0 <= x <= 1
    return sum((-1) ** j * x ** (2 * j + sine) / factorial(2 * j + sine) for j in range(n))


def sinlo(x):
    return series(x, 1, 8)


def sinhi(x):
    return series(x, 1, 9)


def coslo(x):
    return series(x, 0, 8)


def run():
    n, N, rho, alpha = 4, 5, F(3, 4), F(1, 10**11)
    c = lambda l: 2 / (3 + rho ** (2 * l))
    H = (n + 1) * comb(n + N, n + 1) ** 2
    assert H == 79380
    L2 = 4 * n * (2 * N + n - 1) ** 2 * H / (c(1) * c(2)) ** 2
    K = 8 * H / (9 * (1 - rho**2) * rho**n * (c(1) * c(2)) ** 2)
    assert L2 < 44000**2 and alpha * 44000 < 1 and K < 4447000
    terms = [4 * rho ** (2 * z) * abs(moment(n, N, z)) / (9 * c(1) * c(2)) for z in range(N, 13)]
    ratio = rho**2 * F(12, 12 - N + 1)
    assert ratio == F(27, 32)
    T = sum(terms[:-1]) + terms[-1] / (1 - ratio)
    assert T < F(68, 1000)
    eta = F(1, 1000)
    lo, hi = F(965, 10**6), F(10365, 10**7)
    delta = alpha * K / 2
    assert 2 * delta**2 < min(hi - eta, eta - lo) ** 2
    assert (1 - hi) ** 2 > 2 * T * T
    # Machin identity, alternating at the two positive arguments.
    p0, p1 = F(314159265358979, 10**14), F(314159265358980, 10**14)
    assert p0 < 16 * atan(5, 20) - 4 * atan(239, 21) < 16 * atan(5, 21) - 4 * atan(239, 20) < p1
    # Lower counts. R=asin(2 sqrt(hi)) < r. Twelve radius-r
    # balls fail to cover either surviving arc, and 1829 shots fail
    # on the flat product, by the planar covering inequality.
    r = F(6444, 100000)
    assert sinlo(r) ** 2 > 4 * hi
    assert (4 * p0**2) ** 2 > 3 * (1829 * 3 * r**2) ** 2
    assert 2 * sinhi(12 * r) ** 2 < (1 - hi) ** 2
    assert 2 * r + p1 / 2 < p0  # 2 b_eta < pi/2
    # Staggered 58 by 68 lattice, modulo the simultaneous antipode.
    assert (p1 * (F(1, 68) + F(68, 4 * 58**2))) ** 2 < 4 * lo
    # Four axes in each factor. The angle after the fifth
    # projection is less than 1.578. Eighteen cells suffice.
    W = F(1742, 1000)
    w = F(1578, 1000)
    assert W < 2 * p0 / 3
    assert 2 * (sinlo(W / 2) * coslo(p1 / 8)) ** 2 > (1 - lo) ** 2
    assert 2 * (sinlo(w / 2) * coslo((W - w) / 2)) ** 2 > (1 - lo) ** 2
    assert coslo(w / 36) > 1 - lo
    assert (1 - eta) ** 2 > 2 * (delta + F(1, 10**6)) ** 2
    assert 2 * (delta + F(1, 10**6)) ** 2 < (eta - lo) ** 2
    # Implementation precision. Bound a full turn from the same Machin series.
    turn = F(6283185307179586476, 10**18)
    assert (
        turn
        < 32 * atan(5, 20) - 8 * atan(239, 21)
        < 32 * atan(5, 21) - 8 * atan(239, 20)
        < turn + F(1, 10**18)
    )
    step = F(1, 10**18)
    v = F(158, 100)
    assert p1 / 2 < v and v * v / 2 < F(5, 4) and v * v / 12 < F(1, 4)
    for k in (24, 25):
        assert 26 * step + v**k / factorial(k) < F(1, 10**15)
    h = F(707106781186, 10**12)
    u = F(999999999999, 10**12)
    assert 2 * h * h < 1 < 2 * (h + F(1, 10**12)) ** 2
    assert 2 * h * h * (1 + 2 * F(1, 10**15)) ** 2 < 1 and u * (1 + 2 * F(1, 10**15)) < 1
    assert p1 / (2**36) + F(2, 10**13) < F(1, 10**10)
    E = F(706424, 10**6)
    assert 2 * (E - delta - F(1, 10**9)) ** 2 > (1 - eta) ** 2
    assert 2 * (E + F(1, 10**9)) ** 2 < (1 - lo) ** 2
    assert 2 * F(7063996744, 10**10) ** 2 < (1 - eta) ** 2
    z = alpha * 44000 / 2
    assert delta * z * z / (1 - z) < F(11, 10**19)
    return dict(
        radial_moments=polynomials(),
        H=H,
        K=str(K),
        delta=str(delta),
        L_upper=44000,
        T_upper=str(F(68, 1000)),
        Gamma=str(alpha * rho ** (n + 2)),
        eta_lower=str(lo),
        eta_upper=str(hi),
        adaptive=[2 * 13 - 1, 2 * 5 + 2 * 18 - 1],
        fixed=[1830, 58 * 68 // 2],
        R_upper=str(r),
    )


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
