"""Exact pole cancellations and a nonvanishing normal trace at kR=2.

The Bessel starts and fixed-point arithmetic are from equator.py. Only the
two cylindrical starting orders at 2 are used here. The real-variable
Chebyshev bound is valid throughout the interval from -1 to 1.
"""

import json
from fractions import Fraction as F
from math import factorial, isqrt

from equator import ONE, STEP, ZERO, I, P, starts, up

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def pole_moments():
    count = 0
    for m in range(1, 10):
        for delta in (F(1, 2 * m + 2), F(1, 147), F(1, 301)):
            poles = [1 - j * delta for j in range(1, 2 * m + 1)]
            weights = [F((-1) ** j, factorial(j) * factorial(2 * m - j - 1)) for j in range(2 * m)]
            for n in range(2 * m):
                moment = sum(c * x**n for x, c in zip(poles, weights, strict=True))
                assert moment == (0 if n < 2 * m - 1 else delta ** (2 * m - 1))
                count += 1
            assert sum(c / (1 - x) for x, c in zip(poles, weights, strict=True)) == 1 / (
                delta * factorial(2 * m)
            )
            count += 1
    return count


def normal():
    N = 18
    modes = list(starts(2 * STEP)[0])
    for n in range(1, N):
        modes.append(tuple(y.scale(n) - x for x, y in zip(modes[-2], modes[-1], strict=True)))
    before, last = modes[-2][1], modes[-1][1]
    assert last.b < before.a and before.b < 0
    # Successive magnitudes from this order grow by at least N-1.
    tail = up(2 * P * P, (N - 2) * last.lower())
    assert tail * 10**10 < P
    coeffs = []
    lipschitz = 0
    for n, (j, y) in enumerate(modes):
        d = j * j + y * y
        a, b = j / d, -y / d
        for _ in range(n % 4):
            a, b = -b, a
        if n:
            a, b = a.scale(2), b.scale(2)
        coeffs.append((a, b))
        lipschitz += (a.mag() + b.mag()) * n * n
    cells = 1024
    margin = None
    for i in range(cells):
        x = I.rational(2 * i + 1 - cells, cells)
        p, q = ZERO, ONE
        re = im = ZERO
        for a, b in coeffs:
            re, im = re + q * a, im + q * b
            p, q = q, (x * q).scale(2) - p
        lower = isqrt(re.lower() ** 2 + im.lower() ** 2) - up(lipschitz, cells) - tail
        margin = lower if margin is None else min(margin, lower)
    assert margin > P // 10
    return dict(
        kR=2,
        orders=N,
        cells=cells,
        slope_upper=up(lipschitz, P),
        reduced_trace_lower_millionths=margin * 10**6 // P,
    )


if __name__ == "__main__":
    print(json.dumps(dict(normal=normal(), exact_moments=pole_moments()), indent=2))
