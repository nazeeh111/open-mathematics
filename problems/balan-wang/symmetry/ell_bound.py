"""A lower bound for the score of the two-circle design, using integers only.
The grid has m sites on each circle. The second circle loses one measurement
after the columns have been made orthonormal. All products round upward.
"""

import sys
from fractions import Fraction as F
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "elliptic"))
from rate import PI, D, error, exp, q, require, sinecos

UNIT = 10**24


def kernel(m, half, t=F(4, 5)):
    # D(z) with horizontal argument (j-half/2)/m, on the two real circles.
    require(type(m) is int and m >= 2 and half in [0, 1], "kernel labels")
    r = exp(-t * PI)
    require(10 * r.b < D, "aspect range")
    pw = [q(1)]
    for _ in range(60):
        pw.append(pw[-1] * r)
    ret = []
    for h in range(2):
        for j in range(m):
            x = abs(2 * j - half)
            s, c = sinecos(PI * min(x, 2 * m - x) / (2 * m))
            # sin(pi*x), cos(2*pi*x) in the reduced argument
            y = 2 * s if not h else exp(t * PI / 4)
            g = 1 - 2 * s * s
            for k in range(1, 29):
                v = pw[2 * k - h]
                y = y * (1 - 2 * g * v + v * v)
            # Omitted product differs from one by less than 10^-54.
            ret.append(y * (1 + error(F(1, 10**54))))
    return ret


def div_up(x, y):
    require(x.a > 0 and y.a > 0, "zero theta factor")
    return (x.b * UNIT + y.a - 1) // y.a


def mul_up(x, y):
    return (x * y + UNIT - 1) // UNIT


def profile(m):
    K = kernel(m, 0)
    G = kernel(m, 1)
    n = 2 * m

    def plus(i, j):
        return (i % m + j % m) % m + m * ((i // m) ^ (j // m))

    neg = [(-i) % m + m * (i // m) for i in range(n)]
    add = [[plus(i, j) for j in range(n)] for i in range(n)]
    table = [[0] * n for _ in range(2)]
    for y in range(1, n):
        # Offset y between the exchanged labels. Record upper products for
        # the number of selected sites and their sum in Z_m x Z_2.
        dp = [[0] * n for _ in range(m)]
        dp[0][0] = UNIT
        r = 0
        for j in range(1, n):
            if j == y:
                continue
            z = div_up(K[add[y][neg[j]]], K[j])
            r += 1
            for count in range(min(r, m - 1), 0, -1):
                old, new = dp[count - 1], dp[count]
                for pos, v in enumerate(old):
                    if v:
                        t = add[j][pos]
                        new[t] = max(new[t], mul_up(z, v))
        for h in range(2):
            bias = m * ((h * m) % 2)
            top = 0
            for pos, v in enumerate(dp[-1]):
                if v:
                    den = add[pos][bias]
                    top = max(top, mul_up(v, div_up(G[add[y][den]], G[den])))
            table[h][y] = top
    return table


def lower(m, den=10**13):
    z = profile(m)
    r = max(sum(sorted(row)[-m:]) for row in z)
    c = max(sum(sorted(z[h][:m] + z[1 - h][m:])[-m:]) for h in range(2))
    return isqrt((den * UNIT) ** 2 // (UNIT**2 + r * c)), den


if __name__ == "__main__":
    for m in map(int, sys.argv[1:] or [11, 12, 13, 14, 16]):
        lo, den = lower(m)
        bound = {
            11: 1726893383,
            12: 769654806,
            13: 351675971,
            14: 160337232,
            16: 32615796,
        }
        if m in bound:
            require(lo >= bound[m] and den == 10**13, "printed elliptic lower bound")
            if m == 16:
                require(2 * lo**2 > 44500000**2, "even-order improvement")
        print(m, lo, den, flush=True)
