"""Integer-only enclosures for the 24-gon test. Python 3.10+, no dependencies.

An interval is a pair of integer numerators with common denominator S.
All division rounds outward.  No value of pi or a Bessel function is trusted.
"""
from collections import Counter
from functools import lru_cache
from math import factorial, isqrt
import json

S = 10**50


def check(b):
    if not b:
        raise ArithmeticError("enclosure failed")


def exact(i):
    return (i*S, i*S)


def plus(a, b):
    return a[0]+b[0], a[1]+b[1]


def minus(a, b):
    return a[0]-b[1], a[1]-b[0]


def mul(a, b):
    x = [i*j for i in a for j in b]
    return min(x)//S, -(-max(x)//S)


def scale(a, n, d=1):
    check(d > 0)
    x = (a[0]*n, a[1]*n)
    return min(x)//d, -(-max(x)//d)


def root(a):
    check(a[0] >= 0)
    return isqrt(a[0]*S), isqrt(a[1]*S)+1


def series(t, order):
    # sum (-t)^j / (j! (j+order)!).  The series alternates with
    # decreasing terms after j=4 on [0,16]. Enclose the first omitted term.
    check(0 <= t[0] <= t[1] <= 16*S and order in (0, 1, 2))
    s = u = scale(exact(1), 1, factorial(order))
    for j in range(1, 47):
        u = scale(mul(u, t), -1, j*(j+order))
        s = plus(s, u)
    tail = scale(mul(u, t), -1, 47*(47+order))
    return s[0]+min(0, tail[0]), s[1]+max(0, tail[1])


def first_root():
    # t = kappa^2/4.  F1'(t)=-F2(t). On [0,4], F2 is at least
    # 1/2-t/6+t^2/48-t^3/720, decreasing to 7/90.
    lo, hi = 0, 4*S
    check(series((lo, lo), 1)[0] > 0 and series((hi, hi), 1)[1] < 0)
    for _ in range(120):
        mid = (lo+hi)//2
        a, b = series((mid, mid), 1)
        if b < 0:
            hi = mid
        else:
            check(a > 0)
            lo = mid
    return lo, hi


def polygon():
    # Addition by exactly 15 degrees, starting at (1,0).
    a, b = root(exact(6)), root(exact(2))
    cos, sin = scale(plus(a, b), 1, 4), scale(minus(a, b), 1, 4)
    x, y = exact(1), exact(0)
    out = []
    for _ in range(24):
        out.append((x, y))
        x, y = minus(mul(cos, x), mul(sin, y)), plus(mul(sin, x), mul(cos, y))
    check(x[0] <= S <= x[1] and y[0] <= 0 <= y[1])
    return out


def samples():
    unit = polygon()
    v = [(scale(x, 1, 100), scale(y, 1, 100)) for x, y in unit]
    w = [(plus(x, a), plus(y, b)) for a, b in unit[::3] for x, y in v]
    return v, w


def enclosure(z, digits=15):
    def decimal(n):
        q, r = divmod(abs(n), 10**digits)
        return ('-' if n < 0 else '') + str(q) + '.' + str(r).zfill(digits)
    t = S//10**digits
    return [decimal(z[0]//t), decimal(-(-z[1]//t))]


def certify():
    t = first_root()
    lo, hi = series(t, 0)
    check(hi < 0)
    c = S*S//(-lo), -((-S*S)//(-hi))
    check(2*S < c[0] <= c[1] < 3*S)
    v, w = samples()

    @lru_cache(maxsize=None)
    def p(d2):
        # Every nonidentical point pair is beyond the compact bump.
        check(d2[0] > S//10**6)
        return scale(plus(exact(1), mul(c, series(mul(t, d2), 0))), 1, 6)

    def pair(X, Y):
        bins = Counter()
        for i, (x, y) in enumerate(X):
            for j, (a, b) in enumerate(Y):
                if X is Y and i == j:
                    bins[None] += 1
                else:
                    u, z = minus(x, a), minus(y, b)
                    l, h = plus(mul(u, u), mul(z, z))
                    g = 10**20
                    bins[(l//g*g, -(-h//g)*g)] += 1
        total = exact(0)
        for key, count in bins.items():
            term = exact(1) if key is None else p(key)
            total = plus(total, scale(term, count))
        return scale(total, 1, len(X)*len(Y))

    A, B, C = pair(v, v), pair(v, w), pair(w, w)
    D = minus(plus(A, scale(plus(B, C), 4)), scale(exact(3), 1, 2))
    E = minus(A, scale(exact(1), 1, 2))
    basic = minus(E, scale(D, 2))
    sharp = minus(E, scale(D, 5, 3))
    linear = minus(exact(3), plus(A, scale(plus(B, C), 10)))
    check(basic[0] > 13*S//1000 and sharp[0] > 27*S//1000)
    check(linear[0] > 41*S//1000)
    out = dict(kappa=scale(root(t), 2), c=c, A=A, B=B, C=C, D=D,
               original_violation=basic, sharp_violation=sharp,
               linear_violation=linear)
    return {k: enclosure(z) for k, z in out.items()}


if __name__ == '__main__':
    print(json.dumps(certify(), indent=2))
