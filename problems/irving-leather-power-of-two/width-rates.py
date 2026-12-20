#!/usr/bin/env python3
"""Only integer and rational arithmetic for the width theorem."""
from fractions import Fraction as F
from functools import cache
from math import comb

if not __debug__:
    raise SystemExit("Enable assertions.")

CAP = {8: 43, 9: 67, 10: 98, 11: 140}
POINTS = (F(0), F(1221, 10000), F(3, 23), F(31, 212), F(24, 149), F(16, 85))


def first(x):
    return (1-2*x)*(3-4*x)/(4*x*x)


def late(q, x):
    return CAP[q]*(F(1, 5)-x)/(q*x-1)


def bounds(n):
    """Floor the upper bound on each antichain count before using it again."""
    w = n//5
    a = total = 1
    for j in range(1, w+1):
        b = (n-2*j+2)*(3*n-4*j)
        c = 4*j*j
        for q, h in CAP.items():
            r, s = h*(w-j+1), q*j-n
            if s > 0 and r*c < b*s:
                b, c = r, s
        a = a*b//c
        total += a
    return total


@cache
def logs(x):
    """Lower and upper bounds by the series for twice arctanh."""
    assert x > 0
    if x < 1:
        lo, hi = logs(1/x)
        return -hi, -lo
    if x > 2:
        a, b = logs(x/2)
        c, d = logs(F(2))
        return a+c, b+d
    z = (x-1)/(x+1)
    lo = 2*sum(z**j/j for j in range(1, 33, 2))
    return lo, lo+2*z**33/(33*(1-z*z))


def primitive(x, a, b):
    """Enclose (y log y - y)/b with y = a+b x."""
    v = a+b*x
    if not v:
        return F(0), F(0)
    return sorted(v*(l-1)/b for l in logs(F(v)))


def integral():
    a, b, c, d, e, f = POINTS
    assert first(b) > late(11, b)
    assert late(11, c) == late(10, c)
    assert late(10, d) == late(9, d)
    assert late(9, e) == late(8, e)
    assert late(8, f) == 1
    val = F(0)
    for i, (x, y) in enumerate(zip(POINTS, POINTS[1:])):
        q = 12-i
        if i == 0:
            terms = [(1, 1, -2), (1, 3, -4), (-2, 0, 2)]
        else:
            terms = [(1, CAP[q]*F(1, 5), -CAP[q]), (-1, -1, q)]
        for k, l, r in terms:
            u = primitive(x, l, r)
            v = primitive(y, l, r)
            val += max(k*(x1-x0) for x1 in v for x0 in u)
    scale = 10**10
    u = -((-scale*val)//1)
    lower = logs(F(57, 25))[0]
    assert val <= F(u, scale) < lower
    print("integral ceil", u, "log(57/25) floor", (scale*lower)//1, "scale", scale)


def finite():
    a, b = 1, 2
    for k in range(1, 19):
        n = 2**k
        cap = bounds(n)
        if k >= 2:
            assert 4*cap < b
        else:
            assert cap == 1 and b == 2
        print("k", k, "n", n, "width", n//5, "ceil(ppm)", (10**6*cap+b-1)//b, flush=True)
        if k == 16:
            assert b*10000**n > 22801**n
            print("lower base certified at 65536")
        if k < 18:
            a, b = b, 3*b*b-2*a**4
    n = 2**19
    # (22801/22800)^n, lower bounded by the first terms of the binomial.
    rhs = sum(F(comb(n, i), 22800**i) for i in range(23))
    assert 4*(1+F(n, 5))*F(57, 25)**5 < rhs
    print("tail comparison certified from", n)


if __name__ == "__main__":
    integral()
    finite()
