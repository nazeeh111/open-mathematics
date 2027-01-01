"""A one-sided size test. Finite integer proof for dimensions two and three.

The unknown wall is absent from the proof input. See paper/shift.tex.
The search splits closed rectangles until either the comparison ball
contains them or an upper bound on a real rotated projection is < 1.
"""

import json
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial

from barrier import radial
from equator import ONE, STEP, ZERO, I, P, ration, up
from noisy_wave import root

if not __debug__:
    raise RuntimeError("Run without optimization.")

N = 14
STOP = 8
M = 1024
ROWS = ((2, F(9, 8), F(17, 8), F(61, 16), F(2)), (3, F(15, 8), F(1), F(71, 16), F(3, 2)))
# Use integers scaled by W for the repeated rectangle tests.
W = 10**28


def bessel_positive(n, t):
    # Normalized regular degree one on 0<=s<=t, evaluated as a polynomial
    # in (s/t)^2 with an alternating series remainder of positive sign.
    order = 13
    a = [F(1)]
    for i in range(1, order + 1):
        a.append(-a[-1] * t * t / (2 * i * (2 * i + n)))
    assert t * t < 2 * (order + 2) * (2 * (order + 2) + n)
    b = [sum(a[i] * F(comb(k, i), comb(order, i)) for i in range(k + 1)) for k in range(order + 1)]
    assert min(b) > 0
    return int(min(b) * 10**6)


def asc(x):
    return up(x.b * W, P)


@lru_cache(None)
def trig_table(key):
    # |key| <= STOP * STEP * M. Small integer Taylor recurrence.
    assert abs(key) <= STOP * STEP * M
    unit = STEP * M
    arg = abs(key)
    lo1 = hi1 = co0 = co1 = W
    lo2 = sn0 = W * arg // unit
    hi2 = sn1 = up(W * arg, unit)
    num = -arg * arg
    for j in range(1, 37):
        den = unit**2 * (2 * j)
        lo1, hi1 = hi1 * num // (den * (2 * j - 1)), up(lo1 * num, den * (2 * j - 1))
        lo2, hi2 = hi2 * num // (den * (2 * j + 1)), up(lo2 * num, den * (2 * j + 1))
        co0 += lo1
        co1 += hi1
        sn0 += lo2
        sn1 += hi2
    assert W * STOP**74 < factorial(74) and W * STOP**75 < factorial(75)
    if key < 0:
        sn0, sn1 = -sn1, -sn0
    return co0 - 1, co1 + 1, sn0 - 1, sn1 + 1


@lru_cache(None)
def angular(n, j):
    assert -M <= j <= M
    z = I.rational(j, M)
    p = [ONE, z]
    for l in range(1, N):
        if n == 2:
            p.append((z * p[-1]).scale(2) - p[-2])
        else:
            p.append(((z * p[-1]).scale(2 * l + 1) - p[-2].scale(l)).scale(1, l + 1))
    return [(v.a * W // P, asc(v)) for v in p]


def product(a, b, c, d):
    vals = a * c, a * d, b * c, b * d
    return min(vals) // W, up(max(vals), W)


def check(n, x, c, L, mu):
    assert n in (2, 3) and STEP == 1024 and L > c + x and x < 2
    lo = int((L - c) * STEP)
    assert F(lo, STEP) == L - c and x * STEP == int(x * STEP)
    order_margin = bessel_positive(n, L)
    num = c.numerator
    den = c.denominator
    width = L * STEP
    assert int(width) == width
    cc = int(c * STEP)
    assert cc * den == num * STEP
    width = int(width)
    table = radial(n, int(x * STEP), N)
    mu0 = ration(mu)
    g = root(ONE + mu0 * mu0).scale(1, 2)
    weight = []
    for l in range(N + 1):
        a, b = table[l]
        z = mu0 * a - b
        assert a.a > 0 and z.a > 0
        if l == N:
            assert z.a > (mu0 * table[N - 1][0] - table[N - 1][1]).b
        d = (1 if l == 0 else 2) if n == 2 else 2 * l + 1
        weight.append((a / z).scale(d))
    ratio = (
        (1 + F(1, N))
        * x
        * x
        * (1 / (L - c) + F(1, 2 * N)) ** 2
        / ((1 - x / (2 * N)) * (1 - x * x / (4 * N)))
    )
    assert ratio < F(2, 3)
    # This common envelope also bounds the ratios for powers 0 and 1:
    # the Hankel ratio upper bound v/r+1 is >=1.
    w0 = sum(weight, ZERO) + I(0, 2 * weight[N].b)

    @lru_cache(None)
    def row(i):
        vals = radial(n, i, N)
        h = [root(a * a + b * b) for a, b in vals[: N + 1]]
        inv = I.rational(STEP, i)
        w2 = ZERO
        deriv2 = ZERO
        angular2 = ZERO
        allterms = ZERO
        coeffs = []
        for l in range(N + 1):
            a, b = vals[l]
            h1 = h[1] if l == 0 else h[l] * (ONE + inv.scale(l + n - 2))
            h2 = (h1 * inv).scale(n - 1) + h[l] * (ONE + (inv * inv).scale(l * (l + n - 2)))
            w2 = w2 + (a * a + b * b) * weight[l]
            allterms = allterms + weight[l] * h[l]
            deriv2 = deriv2 + weight[l] * (h[l] + h1.scale(2) + h2)
            angular2 = angular2 + weight[l] * h[l].scale((STOP + l * l) ** 2)
            v = (mu0 * a - b) * weight[l].scale(1, 2)
            w = (mu0 * b + a) * weight[l].scale(1, 2)
            for _ in range(l % 4):
                v, w = -w, v
            coeffs.append((v.a * W // P, asc(v), w.a * W // P, asc(w)))
        w2 = w2 + I(0, 2 * ((h[N] * h[N]) * weight[N]).b)
        rem = g * weight[N] * h[N].scale(2)
        radius = g * root(w0 * w2)
        return (
            coeffs,
            asc(rem + radius),
            asc(deriv2 * g),
            asc(angular2 * g),
            asc(g * allterms + rem + radius),
        )

    @lru_cache(None)
    def value(i, j):
        a = b = e = f = 0
        for (p, q, r, s), (u, v) in zip(row(i)[0], angular(n, j), strict=True):
            t, h = product(p, q, u, v)
            a += t
            b += h
            t, h = product(r, s, u, v)
            e += t
            f += h
        y, z, u, v = trig_table(i * j)
        return product(a, b, y, z)[1] + product(e, f, u, v)[1]

    far = row(STOP * STEP)[4]
    assert far < W
    stack = [(lo, STOP * STEP, -M, M, 0)]
    inside = outside = 0
    maximum = far
    depth = 0
    while stack:
        a, b, u, v, l = stack.pop()
        depth = max(depth, l)
        # Squared distance is convex in radius and decreasing in cosine.
        if all((i * i + cc * cc - width**2) * M < 2 * i * cc * u for i in (a, b)):
            inside += 1
            continue
        _, r, rr, zz, _ = row(a)
        er = up(rr * (b - a) ** 2, 8 * STEP**2)
        ez = up(zz * (v - u) ** 2, 8 * M**2)
        bound = r + er + ez + max(value(a, u), value(a, v), value(b, u), value(b, v))
        if bound < W:
            maximum = max(maximum, bound)
            outside += 1
        elif (er >= ez and b - a > 1) or v - u == 1:
            assert b - a > 1, (a, b, u, v, bound / W)
            k = (a + b) // 2
            stack.extend([(a, k, u, v, l + 1), (k, b, u, v, l + 1)])
        else:
            assert v - u > 1
            k = (u + v) // 2
            stack.extend([(a, b, u, k, l + 1), (a, b, k, v, l + 1)])
    return dict(
        dimension=n,
        enclosing=str(x),
        offset=str(c),
        comparison=str(L),
        multiplier=str(mu),
        order_margin_millionths=order_margin,
        inside=inside,
        positive=outside,
        far_upper_millionths=up(far * 10**6, W),
        all_upper_millionths=up(maximum * 10**6, W),
        maximum_depth=depth,
        radial_rows=row.cache_info().currsize,
        corner_tests=value.cache_info().currsize,
    )


def run():
    return [check(*case) for case in ROWS]


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
