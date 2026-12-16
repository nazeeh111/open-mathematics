#!/usr/bin/env python3
"""Direct Laurent checks of the product order and composite-modulus steps."""
from collections import defaultdict
from itertools import product
from binary import (inputs, unpack, combine, divide_series, hits, compose, sample,
                    check_binary, flip)


def poly(seq):
    return {i: c for i, c in enumerate(seq) if c}


def column(f):
    return tuple(map(poly, f))


def scaled(p, t=0, sign=1):
    return {t+i: sign*c for i, c in p.items()}


def rev(p, t=0, sign=1):
    return {t-i: sign*c for i, c in p.items()}


def add(a, b, sign=1):
    c = a.copy()
    for i, coeff in b.items():
        c[i] = c.get(i, 0) + sign*coeff
    return {i: v for i, v in c.items() if v}


def mul(a, b):
    c = defaultdict(int)
    for j, x in a.items():
        for i, y in b.items():
            c[i+j] += x*y
    return {i: v for i, v in c.items() if v}


def divide(p, n):
    assert all(q % n == 0 for q in p.values())
    return {i: v//n for i, v in p.items()}


def perp(f, t=0):
    a, b = f
    return rev(b, t, -1), rev(a, t)


def det(f, g):
    return add(mul(f[0], g[1]), mul(f[1], g[0]), -1)


def dot(f, g):
    return add(mul(rev(f[0]), g[0]), mul(rev(f[1]), g[1]))


def norm(f):
    q = dot(f, f)
    assert list(q) == [0] and q[0] > 0
    return q[0]


def prod(f, k):
    a, b = f
    c, d = k
    return add(mul(a, c), mul(rev(b), d), -1), add(mul(b, c), mul(rev(a), d))


def quotient(h, w):
    n = norm(h)
    k = divide(dot(h, w), n), divide(det(h, w), n)
    assert all(abs(v) == 1 for p in k for v in p.values()) and prod(h, k) == w
    return k


def symmetric(s):
    return {max(s)+min(s)-i for i in s} == set(s)


def half(f):
    a, b = f
    assert set(a) == set(b) and symmetric(a)
    t = min(a)+max(a)
    g = tuple(divide(add(p, q), 2) for p, q in zip(f, perp(f, t)))
    assert prod(g, ({0: 1}, {t: -1})) == f
    assert set(g[0]) == set(g[1]) and 2*len(g[0]) == len(a) and 2*norm(g) == norm(f)
    return g


def check_order(f, seed):
    t = len(f[0])-1
    d = len(seed[0])//2
    F, R = column(f), column(flip(f))
    H, U = half(column(seed)), half(F)
    assert norm(H) == 2*d and not symmetric(H[0])
    C, D = quotient(H, U)
    assert norm((C, D)) == 10
    JD = rev(D, t)
    assert set(C).isdisjoint(JD) and len(C) == len(D) == 5
    assert {max(C)-i for i in C} == {i-min(JD) for i in JD}
    assert {i-min(C) for i in C} != {i-min(JD) for i in JD}
    E = add(C, JD), add(JD, C, -1)
    assert prod(E, (H[0], rev(H[1], t))) == R
    assert set(E[0]) == set(C) | set(JD) and symmetric(E[0])
    first = half(E)
    assert norm(first) == 10
    divide(det(R, first), 5)
    M, N = quotient(first, R)
    left = M, rev(N, t)
    assert len(M) == 2*d and set(M) == set(left[1]) and symmetric(M)
    assert prod(left, (first[0], rev(first[1], t))) == F
    W = half(left)
    assert norm(W) == 2*d
    divide(det(F, W), d)
    assert norm(quotient(H, W)) == 1


def check_moduli(f, d, divisor):
    # A deliberately Laurent input and a nonunit scalar force checks
    # in the full residue ring. No division by a residue is performed.
    F = column(f)
    X, Y = F
    U = half(F)
    V = tuple(add(scaled(p, -11, divisor), scaled(q, 19)) for p, q in zip(U, perp(U)))
    assert 1 < divisor < d and not d % divisor and not len(f[0]) % d
    for W in (U, V, perp(V)):
        divide(det(F, W), d)
        divide(det(F, perp(W)), d)
        for a, b in zip(perp(W), perp(F)):
            divide(add(mul(rev(X), a), mul(rev(W[0]), b), -1), d)
        for K in (U, V, perp(V)):
            divide(det(W, K), d)
            divide(dot(W, K), d)


def localization():
    # For the explicit short-admitting input, reverse(X) cannot become
    # a unit merely by inverting X in F_5[z,z^-1].
    x, y = unpack("+------++--++-+-+++-"), unpack("+---+-+--+-++------+")
    assert (x, y) in inputs(20) and hits((x, y), 5)
    F = column((x, y))
    H = half(half(F))
    assert norm(H) == 10
    divide(det(F, H), 5)
    a, n = [1], len(x)-1
    assert x[0] == 1 and x[-1] != 0
    for _ in range(n):
        t = [0]*(len(a)+n)
        for j, c in enumerate(a):
            for k, val in enumerate(x):
                t[j+k] += c*val
        for j in range(len(t)-1, n-1, -1):
            v = t[j]
            for k, val in enumerate(x):
                t[j-k] -= val*v
        assert not any(t[n:])
        a = [c%5 for c in t[:n]]
    assert any(a)
    print("X^19 mod (5, reverse X), from constant term", a, flush=True)


if __name__ == "__main__":
    localization()
    for d in (5, 13):
        count = 0
        for p, q in product(sample(inputs(2*d), 3), sample(inputs(10), 3)):
            check_order(compose(p, q), p)
            count += 1
        print("20d quotient identities, both directions", d, count, flush=True)
    for d, p, q, e in ((25, 10, 10, 5), (65, 10, 26, 5), (65, 26, 10, 13), (169, 26, 26, 13)):
        check_moduli(compose(inputs(p)[0], inputs(q)[1]), d, e)
        print("Composite closure and divisibility", d, "nonunit", e, flush=True)
