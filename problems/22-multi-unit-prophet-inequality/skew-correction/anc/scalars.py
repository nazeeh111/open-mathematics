"""Recompute the constants of the signed Gaussian comparison, all rational."""

from fractions import Fraction as F
from math import factorial, prod


def series():
    # Gaussian support at t=3. This upper bound for Euler's number also
    # follows directly by summing the exponential series with a geometric tail.
    e = sum((F(1, factorial(i)) for i in range(18)), F()) + F(19, 18 * factorial(18))
    assert e < F(2718281829, 10**9)
    assert e**9 < F(901, 10) ** 2
    p = sum(F(3 ** (2 * i + 1), prod(range(1, 2 * i + 2, 2))) for i in range(13))
    assert p >= F(11246, 100)
    assert F(2, 5) * (p + F(1, 3) - F(1, 27)) >= F(901, 20)
    print("Positive part bound, polynomial at 3", p)
    # Residue for the fourth derivative in the positive sign, after
    # subtracting 1/40 times t^2(t^2-5)^2. Variable is t^2.
    assert F(6, 5) * F(1, 2) + F(2, 5) * 6 - F(25, 40) > 0
    assert F(6, 5) * F(1, 8) - F(2, 5) + F(10, 40) == 0
    assert F(6, 5) * F(1, 48) == F(1, 40)
    # Negative sign gives (4*t^2-9)^2/40 plus a positive constant.
    assert F(6, 5) + F(2, 5) * 3 - F(81, 40) > 0
    assert F(6, 5) * F(1, 2) - F(2, 5) * 6 == -F(72, 40)
    # Minimum of 2*r^3 - 9/25*(r^2-delta^2)
    r = F(3, 25)
    assert 2 * r**3 - F(9, 25) * (r * r - F(7, 100) ** 2) > 0
    # Square the estimate of the inverse cube on a unit step.
    from math import comb

    d = [
        sum(
            comb(2, i) * F(3, 5) ** i * comb(3, j - i) * F(-16, 65) ** (j - i)
            for i in range(3)
            if 0 <= j - i <= 3
        )
        for j in range(6)
    ]
    assert d[0] == 1 and d[1] + sum(min(v, 0) for v in d[2:]) >= 0
    print("Inverse cube coefficients", *[str(x) for x in d])


def price():
    # Support the cubic on [12/5,infinity) by its tangent at 29/10.
    t = F(29, 10)
    slope = 3 * t * t + 3 * t - 2
    base = t**3 + F(3, 2) * t * t - 2 * t - 1 - slope * (t - F(12, 5))
    assert (slope, base) == (F(3193, 100), F(14239, 1000))
    assert 4 * slope * base > 1800
    # Absolute moment recursion and the lower bound for the fourth moment.
    h = F(1, 25)
    x = [1, 0]
    for j in range(1, 6):
        x.append(j * (x[-2] + h * x[-1]))
    assert x[4] <= F(301, 100) and x[5] <= F(802, 1000) and x[6] <= F(15211, 1000)
    low = 3 * (1 / (1 + h * h / 4) - h * x[3]) / (1 + 3 * h * h / 4)
    assert low >= F(297, 100)
    fee = x[6] + 3 * x[5] - F(7, 4) * low + 8 * x[3] + x[2] + 1
    assert fee <= F(153, 10)
    assert F(153, 10) * F(21, 5) / 1800 == F(357, 10000)
    print("Tangent coefficient and sixth degree bound", 4 * slope * base, fee)
    assert F(26, 100) + F(97, 1000) * F(4, 7) ** 2 < F(294, 1000)
    assert F(294, 1000) / F(7, 100) == F(21, 5)


def initial():
    # Coefficient after division by h. A quadratic, evaluated by
    # interpolation with its maximum found by completing the square.
    def charge(a):
        b = 1 + F(12, 125) * (1 - a)
        return (F(357, 10000) - F(1175, 10000) + F(8, 15) * F(12, 5) * F(7, 54)) * (
            1 - a
        ) + (
            F(103, 1000)
            + F(8, 15) * F(11, 5) * a * b
            + 2 * (F(54, 1000) + F(43, 1000) * a * b) * (F(100, 7) - F(5, 2))
        ) / 25

    u, v, w = map(charge, (F(0), F(1), F(2)))
    c = (w - 2 * v + u) / 2
    b = v - c - u
    assert c < 0
    maximum = u - b * b / (4 * c)
    assert maximum == charge(-b / (2 * c)) < F(144, 1000)
    left = F(15265, 100000) - F(8, 15) * (F(7, 100) ** 2 + F(7, 54) + F(9, 64))
    assert left > F(59, 10000)
    print("Constant and maximal linear coefficient", left, maximum)
    assert F(7, 100) ** 2 + F(137, 125) * (F(7, 54) + F(11, 5 * 625)) < F(2, 5) ** 2
    assert F(59, 10000) - F(144, 25000) > F(1, 10000)
    assert F(59, 10000) - F(144, 43000) > F(1, 400)
    assert F(8877, 10**6) - F(103, 18000) - F(69 * 641, 1000 * 23603) > F(1, 10000)
    assert 17 * 24245 - 642**2 == 1
    print("Edge and division tests passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run python3 -I -B scalars.py")
    series()
    price()
    initial()
