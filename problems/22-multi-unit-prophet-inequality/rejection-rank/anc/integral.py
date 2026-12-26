"""Enclose the limiting variation by two successive convexity estimates."""

from fractions import Fraction
from math import isqrt

S = 10**26
G = 8192


def pi_bounds():
    # pi/4=arctan(1/2)+arctan(1/3), alternating remainders.
    def series(m):
        return 4 * sum(
            Fraction((-1) ** j, (2 * j + 1) * x ** (2 * j + 1))
            for j in range(m)
            for x in (2, 3)
        )

    lo, hi = series(48), series(49)
    return S * lo // 1, -(-S * hi // 1)


def log_series(a, b):
    # Approximate log(a/b) for 1 <= a/b <= 2 in units of S^-1.
    assert b <= a <= 2 * b
    p, q = a - b, a + b
    y, z = p * p, q * q
    total = 0
    for i in range(1, 52, 2):
        total += 2 * S * p // (q * i)
        p *= y
        q *= z
    return total, total + 26 + (3 * S * p + q - 1) // q


TWO = log_series(2, 1)
DEN = 4 * G * G


def square(x):
    # g_0(t)/t=1+x log x/(1-x) with x=1-t. Input x is over DEN.
    if x == 0:
        return S, S
    if x == DEN:
        return 0, 0
    k = (DEN // x).bit_length() - 1
    a, b = log_series(DEN, x << k)
    a += k * TWO[0]
    b += k * TWO[1]
    low = max(0, S + (-b * x) // (DEN - x))
    high = min(S, S - (a * x) // (DEN - x))
    assert 0 <= low <= high <= S
    return low * low // S, -(-high * high // S)


def enclose():
    # J(x) = sqrt(int_0^x square), concave in x. Integrate the
    # convex inner integrand by the midpoint and trapezoid inequalities.
    cumulative_lo = cumulative_hi = 0
    last = S
    ltr = mid = old = 0
    points = 0

    def step(x, h):
        nonlocal last, cumulative_lo, cumulative_hi, points
        points += 1
        m, _ = square(x - h // 2)
        _, r = square(x)
        cumulative_lo += 2 * h * m
        cumulative_hi += h * (last + r)
        last = r

    for i in range(1, G + 1):
        x = 4 * i * i
        h = 4 * i - 2
        step(x - h, h)
        mid += 2 * h * (isqrt(cumulative_hi * S // (2 * DEN)) + 1)
        step(x, h)
        new = isqrt(cumulative_lo * S // (2 * DEN))
        ltr += h * (new + old)
        old = new
    # All square root floors are applied after division rounded down.
    assert points == 2 * G
    pl, ph = pi_bounds()
    root = isqrt(7 * S * S // 54)
    lo = (ltr // DEN + root) * S // (isqrt(2 * ph * S) + 1)
    top = -(-mid // DEN) + root + 1
    hi = -(-top * S // isqrt(2 * pl * S))
    assert 29708732 * S < lo * 10**8 <= hi * 10**8 < 29708733 * S
    print("Variation constant times", S, lo, hi)
    return lo, hi


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required")
    enclose()
