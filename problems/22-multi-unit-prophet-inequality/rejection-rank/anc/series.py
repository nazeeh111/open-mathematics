"""Check the constant by integrating two different power series exactly."""

from fractions import Fraction
from math import isqrt

U = 10**23
N = 10000
D = 2 * N * N
H = 60
Z = 50000


def ceil(a, b):
    return -(-a // b)


def machin():
    def at(t, n):
        return sum(
            Fraction((-1) ** j, (2 * j + 1) * t ** (2 * j + 1)) for j in range(n)
        )

    lower = 16 * at(5, 18) - 4 * at(239, 7)
    upper = 16 * at(5, 19) - 4 * at(239, 6)
    return U * lower // 1, -(-U * upper // 1)


def loghalf(x):
    # -log(x/D), x/D in [1/2,1].
    assert x <= D <= 2 * x
    a = b = 0
    for j in reversed(range(1, 73)):
        a = (a + U // j) * (D - x) // D
        b = ceil((b + ceil(U, j)) * (D - x), D)
    return a, b + ceil(U, 2**72)


LOG2 = loghalf(D // 2)


def logs(x):
    scale = 0
    while 2 * x < D:
        x *= 2
        scale += 1
    a, b = loghalf(x)
    return a + scale * LOG2[0], b + scale * LOG2[1]


def lower_half(x):
    # x+sum_{m>=2} x^m [(1-2/m)L^2-4L/m^2-4/m^3], L=-log x.
    if x == 0:
        return 0, 0
    a, b = logs(x)
    low = high = 0
    # All computations are outward, including signed coefficients.
    for m in reversed(range(2, H + 1)):
        l = (m - 2) * a * a // (U * m) - ceil(4 * b, m * m) - ceil(4 * U, m**3)
        h = ceil((m - 2) * b * b, U * m) - 4 * a // (m * m) - 4 * U // m**3
        low = low * x // D + l
        high = ceil(high * x, D) + h
    err = ceil(b * b + 4 * b * U + 4 * U * U, U * 2**H)
    return (U * D + low * x) * x // D**2 - err, ceil((U * D + high * x) * x, D**2) + err


def unit():
    # Int_0^1 square = 1-4 sum_{m>=2} m^-3, by absolute integration.
    lo = sum(4 * U // i**3 for i in range(2, Z + 1))
    return U - lo - Z - ceil(2 * U, Z**2), U - lo - 2 * U // (Z + 1) ** 2


def coefficients():
    for m in range(H, 1, -1):
        a = sum(
            Fraction(1, i * (i + 1) * (m - i) * (m + 1 - i) * (m + 1))
            for i in range(1, m)
        )
        yield U * a // 1, -(-U * a // 1)


UNIT = unit()
COEF = tuple(coefficients())


def upper_half(x):
    # Expand the integral over [x,1] in powers of 1-x.
    y = D - x
    a = b = 0
    for l, h in COEF:
        a = a * y // D + l
        b = ceil(b * y, D) + h
    return UNIT[0] - ceil(b * y**3, D**3) - ceil(U, 2 ** (H + 2)), UNIT[
        1
    ] - a * y**3 // D**3


def check():
    # Concavity after the square root. Also compare both formulas at 1/2.
    l, h = lower_half(D // 2)
    a, b = upper_half(D // 2)
    assert max(l, a) <= min(h, b)
    old = 0
    lower = upper = 0

    def integral(x):
        return lower_half(x) if x * 2 < D else upper_half(x)

    for i in range(1, N + 1):
        end = 2 * i * i
        h = 2 * i - 1
        right = isqrt(U * integral(end)[0])
        middle = isqrt(U * integral(end - h)[1]) + 1
        lower += h * (old + right)
        upper += 2 * h * middle
        old = right
    z = isqrt(7 * U**2 // 54)
    pl, ph = machin()
    lo = (lower + D * z) * U // (D * (isqrt(2 * ph * U) + 1))
    hi = ceil((upper + D * (z + 1)) * U, D * isqrt(2 * pl * U))
    print("Power-series interval scaled by", U, lo, hi)
    assert 29708732 * U < lo * 10**8 <= hi * 10**8 < 29708733 * U


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    check()
