"""Integer enclosures for the two optimal harmonic designs in exchange.tex.

Every endpoint in the output is divided by den. Scores refer to exact
Fourier weights, before rounding a measurement array for implementation.
Python 3.11+, standard library only.
"""

import argparse
import json
from math import isqrt, prod


def check(ok, message):
    if not ok:
        raise ValueError(message)


def ceiling(num, den):
    return -((-num) // den)


def cheb(x, d, n):
    """Return d^k times 2 cos(k arccos(x/(2d))), k=0,...,n."""
    a, b, dd = 2, x, d * d
    yield a
    yield b
    for _ in range(2, n + 1):
        a, b = b, x * b - dd * a
        yield b


def chords(n, scale):
    # 2-4/n^2 lies strictly between 2 cos(pi/n) and 2 cos(pi/(2n)).
    # On this interval up to 2, every polynomial for k=1,...,n
    # is strictly increasing. Locate the unique zero for k=n.
    d = n * n
    a, b = 2 * d - 4, 2 * d
    while d < scale * n * n * 8:
        mid = a + b
        a, b, d = 2 * a, 2 * b, 2 * d
        val = list(cheb(mid, d, n))[-1]
        if val == 0:
            a = b = mid
            break
        if val < 0:
            a = mid
        else:
            b = mid
    lower, upper = [], []
    factor = 1
    for u, v in zip(cheb(a, d, n), cheb(b, d, n), strict=True):
        lower.append(u * scale // factor)
        upper.append(ceiling(v * scale, factor))
        factor *= d
    check(lower[n] <= 0 <= upper[n] and min(lower[:n]) > 0, "root isolation")
    return lower, upper


def coefficients(n, m, scale, cosines, upper):
    """Bound absolute harmonic interpolation coefficients times scale.

    Row 0 is evaluation at the antipode. The rest are extrapolations
    to the n-m exterior nodes in their natural order.
    """
    num, den = cosines if not upper else cosines[::-1]
    divide = ceiling if upper else lambda x, y: x // y
    prefix = [1]
    for d in range(1, m):
        prefix.append(prefix[-1] * den[abs(n - 2 * d)])
    bottom = [x * y for x, y in zip(prefix, reversed(prefix), strict=True)]
    for j in range(m - 1, n):
        if j == m - 1:
            r = [num[abs(2 * i - m + 1)] for i in range(m)]
        else:
            r = [num[abs(n - 2 * (j - i))] for i in range(m)]
        common = prod(r) * scale
        yield [divide(common, f * g) for f, g in zip(r, bottom, strict=True)]


def bracket(n, m, digits=16):
    """Closed rigorous bounds for scores and frequency weights."""
    check(type(n) is int and type(m) is int and 2 <= m < n, "need integers 2 <= m < n")
    check(type(digits) is int and digits > 0, "need a positive digit count")
    den = 10**digits
    scale = den * 10**20
    cosines = chords(n, scale)
    lo, hi = (coefficients(n, m, scale, cosines, upper) for upper in (False, True))
    c, d = next(lo), next(hi)
    check(
        min(c) > 0 and all(x <= y for x, y in zip(c, d, strict=True)),
        "coefficient enclosure",
    )
    channel = [den * scale // sum(d), ceiling(den * scale, sum(c))]
    low2 = sum(t * t for t in c)
    high2 = sum(t * t for t in d)
    num = (den * scale) ** 2
    euclidean = [isqrt(num // high2), isqrt(num // low2) + 1]
    # diag(s) V V* diag(s) = (I + |C|^T |C|) / n.
    # Normalize positive row sums to recover the Euclidean weights.
    low_mass = [scale**2] * m
    high_mass = [scale**2] * m
    for a, b in zip(lo, hi, strict=True):
        sa, sb = sum(a), sum(b)
        for i in range(m):
            low_mass[i] += sa * a[i]
            high_mass[i] += sb * b[i]
    check(
        sum(low_mass) <= n * high2 and sum(high_mass) >= n * low2,
        "Parseval consistency",
    )

    def normalized(l, r):
        low, high = sum(l), sum(r)
        return [
            [den * x // high, ceiling(den * y, low)] for x, y in zip(l, r, strict=True)
        ]

    wc = normalized(c, d)
    we = normalized(low_mass, high_mass)
    for x, y in [channel, euclidean, *wc, *we]:
        check(0 <= x <= y and y - x <= 2, "insufficient working precision")
    check(channel[0] > 0 and euclidean[0] > 0, "increase --digits for a positive score")
    return {
        "n": n,
        "m": m,
        "den": den,
        "tau_infinity": channel,
        "tau_2": euclidean,
        "weights_infinity": wc,
        "weights_2": we,
    }


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("n", type=int)
    p.add_argument("m", type=int)
    p.add_argument("--digits", type=int, default=16)
    print(json.dumps(bracket(**vars(p.parse_args()))))
