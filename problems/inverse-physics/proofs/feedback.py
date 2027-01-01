"""Outward rational checks for the small-radius electrical example.

No simulated fields enter this proof. It checks the uniform scalar
inequalities, sharp design parameters and integer implications in
paper/feedback-gates.tex and paper/feedback-example.tex.
"""

import json
from fractions import Fraction as F
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError("run the verification with assertions enabled")


def bounds(x):
    assert x >= 0
    d = 10**36
    j = isqrt((x.numerator * d * d) // x.denominator)
    a, b = F(j, d), F(j + 1, d)
    assert a * a <= x < b * b
    return a, b


def gates():
    # w,tau <= z. 1/(6 sqrt(3)) <= f. All uppercase variables below
    # denote upper bounds, except lower for the single disk strength.
    z = F(1, 10**4)
    f = F(97, 1000)
    assert 108 * f * f > 1
    correction = F(39, 100)
    k = F(22, 10)
    assert 4 * f < correction
    assert 8 * z < F(29, 1000) ** 2
    assert 2 / (1 - F(29, 1000)) ** 2 + correction * z < k
    assert 6 * F(1, 16) ** 2 / (1 - k * z) + z / 2 < F(25, 1000)
    lower = F(399, 100)
    assert 4 - 9 * z > lower and 2 * (4 + 9 * z) < 9
    assert F(25, 1000) + z / 2 < F(26, 1000)
    assert 3 * F(52, 1000) / lower < F(4, 100)
    assert 81 * f < 8 and 3 + 4 * z < lower
    assert 11 * z + F(1415, 1000) < F(3, 2) and F(1415, 1000) ** 2 > 2
    T = F(401, 100)
    assert 4 + 9 * z + 8 * z * z < T
    assert F(3, 2) + F(1415, 1000) + 65 * f * z < 3
    assert F(9, 2) / (1 - k * z) + F(1, 2) < F(52, 10)
    assert F(57, 10) / ((1 - 9 * f * z**2) * lower) < F(3, 2)
    assert (1 - F(3, 2) * z) ** 2 > F(3, 4) and (1 - F(9, 4) * z) ** 2 > F(3, 4)
    upper_pair = 4 * (F(9, 4) + k * (3 + F(9, 4) * z) + correction + k * k / (1 - k * z))
    upper_single = T * (1 + F(81, 16)) + T * T * f
    assert upper_pair < 60 and upper_single < 30
    # Arbitrary unit current at the hardest spacing. b<=.01.
    b = F(1, 100)
    assert b * b == z and 4**2 * 3 < 108 and 1 / (1 - b) < F(102, 100)
    for j, allowed in ((2, F(31, 10)), (4, F(6))):
        assert (j + 1 - j * b) / (1 - b) ** 2 <= allowed
    lower_pair = 4 * (
        6 + f / 2 + F(31, 10) * k + F(102, 100) ** 2 * (correction + k * k / (1 - k * z))
    )
    lower_single = f * (8 + F(102, 100) ** 2 * 16)
    assert lower_pair < 80 and lower_single < 3

    def ceil100(x):
        return -((-100 * x.numerator) // x.denominator)

    return [ceil100(x) for x in (upper_pair, upper_single, lower_pair, lower_single)]


def atan(n, k):
    return sum(F((-1) ** i, (2 * i + 1) * n ** (2 * i + 1)) for i in range(k))


def cos_lo(x):
    assert 0 <= x <= 1
    return sum((-1) ** j * x ** (2 * j) / factorial(2 * j) for j in range(6))


def cos_hi(x):
    return cos_lo(x) + x**12 / factorial(12)


def sin_lo(x):
    assert 0 <= x <= 1
    return sum((-1) ** j * x ** (2 * j + 1) / factorial(2 * j + 1) for j in range(6))


def sin_hi(x):
    return sin_lo(x) + x**13 / factorial(13)


def counts(radius=F(1, 10**7), eta=F(1, 1000)):
    pi0, pi1 = F(3141592653589793, 10**15), F(3141592653589794, 10**15)
    assert pi0 < 16 * atan(5, 20) - 4 * atan(239, 21) < 16 * atan(5, 21) - 4 * atan(239, 20) < pi1
    a, b = bounds(F(3))
    t0 = radius * bounds(12 * a)[0]
    t1 = radius * bounds(12 * b)[1]
    assert t1 < F(1, 10**4) and eta > 60 * t1
    delta = eta - 60 * t1
    assert (pi1 / 6) ** 16 < delta
    # Width <= pi/3+eta. Twelve equal subarcs suffice.
    assert cos_lo((pi1 / 3 + eta) / 24) > 1 - delta
    assert cos_lo(pi1 / 102) ** 2 > 1 - delta
    L = 1 - eta - 160 * t1
    H = 1 - eta - 160 * t0
    assert F(934, 1000) < L < H < 1
    # Fixed: if z0 > cos(pi/47), 47 positive caps cannot cover.
    lo = bounds(7 * L * L - 2 * H - 1)[0] - H
    hi = bounds(7 * H * H - 2 * L - 1)[1] - L
    assert cos_hi(pi0 / 47) < lo < hi < cos_lo(pi1 / 48)
    # Adaptive: 11 caps cannot cover an arc of width 2 asin(L/2).
    # M is a rational upper bound for acos(L).
    M = F(464, 10000)
    assert cos_hi(M) < L and sin_hi(11 * M) < L / 2
    assert sin_lo(F(3, 5)) > H / 2 and 2 * M + F(6, 5) < pi0
    return dict(
        adaptive=[12, 9 + 2 + 4 + 12 + 1],
        fixed=[48, 9 + 51],
        tau_upper_trillionths=int(t1 * 10**12) + 1,
    )


if __name__ == "__main__":
    print(json.dumps(dict(upper_hundredths=gates(), bounds=counts()), indent=2))
