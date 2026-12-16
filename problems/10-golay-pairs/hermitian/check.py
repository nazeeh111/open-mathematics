"""Exact finite checks for rank-two Laurent forms. Run with Python 3.10+."""

from collections import defaultdict
from heapq import heappop, heappush
from itertools import combinations, combinations_with_replacement, product
from math import lcm


# A bit at i is the coefficient of z^i over F_2.
def mask(sites):
    return sum(1 << i for i in sites)


def rev(f):
    return int(bin(f)[2:][::-1], 2)


def coprime(f):
    a, b = f, rev(f)
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length() - b.bit_length())
        a, b = b, a
    return a == 1


def mul(a, b):
    c = 0
    while b:
        c ^= a << ((b & -b).bit_length() - 1)
        b &= b - 1
    return c


def fold(f, r):
    result = 0
    while f:
        result ^= f & ((1 << r) - 1)
        f >>= r
    return result


def orbit(f, r):
    return {fold(f << i, r) for i in range(r)}


def cyclic_tests():
    forms = [f for f in range(1, 1 << 9, 2) if coprime(f)]
    periods = 0
    for f in forms:
        D = f.bit_length() - 1
        for r in range(1, 4 * D + 2):
            periods += 1
            # Equal syndrome columns detect weight two, pair sums detect four.
            cols = [fold(g << j, r) for g in (f, rev(f)) for j in range(r)]
            assert 0 not in cols
            standard = len(set(cols)) < 2 * r
            assert standard == (cols[r] in cols[:r])
            if D and r >= 2 * D:
                assert not standard
            if D and r >= 4 * D:
                assert len({x ^ y for x, y in combinations(cols, 2)}) == r * (2 * r - 1)
    # Test both possible coordinate orders at the common period 4*8 + 1.
    for f, g in combinations_with_replacement(forms, 2):
        equivalent = any(fold(mul(f, rev(h)), 33) in orbit(mul(rev(f), h), 33)
                         for h in (g, rev(g)))
        assert equivalent == (f in (g, rev(g)))
    for D in range(3, 33):
        f = mask([0, 1, D])
        assert coprime(f) == (D % 3 != 2)
        if coprime(f):
            assert rev(f) in orbit(f, 2 * D - 1)
            assert rev(f) not in orbit(f, 2 * D)
    a = lcm(*range(1, 9))
    f = mask([0, a, 2 * a + 1])
    assert coprime(f) and all(fold(f, r) == fold(2, r) for r in range(1, 9))
    assert len(forms) == 85 and periods == 2461
    print(f"{len(forms)} normalized parameters, {periods} cyclic reductions")


# Sparse integer Laurent polynomials. Division must be coefficientwise exact.
def add(a, b, sign=1):
    out = dict(a)
    for i, c in b.items():
        out[i] = out.get(i, 0) + sign * c
    return {i: c for i, c in out.items() if c}


def times(a, b):
    out = defaultdict(int)
    for i, x in a.items():
        for j, y in b.items():
            out[i + j] += x * y
    return {i: c for i, c in out.items() if c}


def divide(a, d):
    assert all(c % d == 0 for c in a.values())
    return {i: c // d for i, c in a.items()}


def star(a):
    return {-i: c for i, c in a.items()}


def inner(u, v):
    return add(times(star(u[0]), v[0]), times(star(u[1]), v[1]))


def det(u, v):
    return add(times(u[0], v[1]), times(u[1], v[0]), -1)


def minimum_tests():
    # All unit-leading prefixes at the smallest modulus.
    p = mask([0, 1, 3, 7])
    assert min(u.bit_count() + (mul(p, u) & 255).bit_count()
               for u in range(1, 256, 2)) == 5
    for d, lam in [(2, 1), (5, 2), (10, 3), (25, 7)]:
        assert (1 + lam * lam) % d == 0
        # Also test a compact Sidon set at d=25. Its differences encode
        # j-i in the quotient by d^4 and j^2-i^2 in the remainder.
        sites = [60 * (i * d**4 + i*i if d == 25 else (1 << i) - 1)
                 for i in range(d * d)]
        b = sites[-1]
        assert len({j - i for i, j in combinations(sites, 2)}) == len(sites) * (len(sites) - 1) // 2
        # Use a nonunit first coefficient when d is composite.
        c = {10: 2, 25: 5}.get(d, 1)
        P = dict.fromkeys(sites, 1)
        u = {s: (-c if s else c) for s in sites}
        v = times(P, u)
        assert v[0] == c and all(v.get(s, 0) % d == 0 for s in sites[1:])
        pairs = []
        for D in (3 * b + 60, 3 * b + 120):
            X = {0: 1, **{D - s: -lam for s in sites}}
            Y = {**P, D: lam}
            divide(add(Y, times({D: lam}, star(X)), -1), d)
            assert all(j % r == 0 for r in range(1, 7) for j in set(X) | set(Y))
            assert (sum(X.values()) % d, sum(Y.values()) % d) == (1, lam)
            pairs.append((X, Y))
        # Direct cross products for the smaller instances.
        if d <= 10:
            (x, y), (a, b1) = pairs
            divide(inner((x, y), (x, y)), d)
            assert min(i for i, t in det(*pairs).items() if t % d) == 2 * b + 60
            assert add(times(y, b1), times(x, a), -1).get(2 * b, 0) % d == 1
    # A common factor can disappear after folding. The period-one raw row is zero,
    # while columns (1,7), (0,25) for (1-z)(v-7u)=0 mod 25 retain index 25.
    g = {0: 1, 1: -1}
    row = (g, times({0: 7}, g))
    basis = (({0: 1}, {0: 7}), ({}, {0: 25}))
    assert det(*basis) == {0: 25} and all(sum(a.values()) == 0 for a in row)
    for h in basis:
        divide(det(row, h), 25)
        for k in basis:
            divide(inner(h, k), 25)
    print("Prefix tests at moduli 2, 5, 10 and 25, including nonunits and index loss")


def golay_tests():
    rows = defaultdict(list)
    for tail in product((-1, 1), repeat=9):
        x = (1,) + tail
        lags = tuple(sum(a * b for a, b in zip(x, x[k:])) for k in range(1, 10))
        rows[lags].append(x)
    supports = set()
    count = 0
    for lags, group in list(rows.items()):
        for x, y in product(group, rows.get(tuple(-a for a in lags), [])):
            count += 1
            F = (dict(enumerate(x)), dict(enumerate(y)))
            assert inner(F, F) == {0: 20}
            if count == 1:
                # A cyclic shift of one row preserves every cyclic lag and the
                # mass. The new top ordinary lag can be nonzero modulo five.
                j = next(k for k in range(1, 10) if x[k - 1] * x[k] != x[0] * x[-1])
                G = (dict(enumerate(x[j:] + x[:j])), F[1])
                norm = inner(G, G)
                assert norm[0] == 20 and abs(norm[9]) == 2
                assert all(norm.get(k, 0) + norm.get(k - 10, 0) == 0 for k in range(1, 10))
            U = tuple({i: (s + t) // 2 for i, (s, t) in enumerate(zip(a, b)) if s == t}
                      for a, b in ((x, [-t for t in y[::-1]]), (y, x[::-1])))
            assert inner(U, U) == {0: 10} and det(F, U) == {9: 10}
            assert U[0].keys() == U[1].keys() and len(U[0]) == 5
            p, q = mask(U[0]), mask(9 - i for i in U[0])
            assert p ^ q == 1023
            supports.add(p)
            P = dict.fromkeys(U[0], 1)
            V = (times({0: -1}, star(U[1])), star(U[0]))

            def inverse(a, b):
                return tuple(divide(add(times(s, a), times(t, b)), 2) for s, t in zip(U, V))

            samples = [F, U, V, ({0: 5}, {}), inverse(star(P), P)]
            images = []
            for H in samples:
                divide(det(F, H), 5)
                a, b = divide(inner(U, H), 5), divide(det(U, H), 5)
                divide(add(times(P, a), times(star(P), b), -1), 2)
                assert H == inverse(a, b)
                images.append((a, b))
            for H, A in zip(samples, images):
                for K, B in zip(samples, images):
                    assert inner(A, B) == times({0: 2}, divide(inner(H, K), 5))
    classes = set()
    for p in supports:
        f = p >> ((p & -p).bit_length() - 1)
        assert coprime(f) and odd_mass(f) == 5
        classes.add(min(f, rev(f)))
        q = 1023 ^ p
        for r in (1, 2, 5, 10):
            code = {(fold(mul(p, a), r), fold(mul(q, a), r)) for a in range(1 << r)}
            assert len(code) == 1 << r
            for x, y in code:
                assert x ^ y == ((1 << r) - 1 if r % 2 == 0 and x.bit_count() % 2 else 0)
            wt = min(x.bit_count() + y.bit_count() for x, y in code if x or y)
            assert wt == (4 if r == 10 else 2)
    assert (count, len(supports), len(classes)) == (32, 8, 4)
    print(f"{count} normalized length-ten Golay pairs, {len(supports)} supports, {len(classes)} classes")


def odd_mass(p):
    q = rev(p)
    memory = (1 << (p.bit_length() - 1)) - 1
    queue, seen = [(0, 0, 0)], set()
    while queue:
        cost, state, parity = heappop(queue)
        if (state, parity) in seen:
            continue
        seen.add((state, parity))
        if not state and parity:
            assert cost % 2 == 0
            return cost // 2
        for bit in (0, 1):
            window = 2 * state + bit
            extra = sum((f & window).bit_count() % 2 for f in (p, q))
            heappush(queue, (cost + extra, window & memory, parity ^ bit))
    raise AssertionError("unreachable odd state")


def infinite_cover_possible(p):
    # A state records sites already occupied by tiles starting before this site.
    states = set(range(1 << (p.bit_length() - 1)))
    edges = {s: {s >> 1} if s & 1 else {(s | t) >> 1 for t in (p, rev(p)) if not s & t}
             for s in states}
    while True:
        live = {s for s in states if edges[s] & states}
        if live == states:
            return bool(live)
        states = live


def packing_tests():
    assert odd_mass(1) == 1
    p = mask([0, 1, 2, 3, 7])
    assert coprime(p) and odd_mass(p) == 5 and not infinite_cover_possible(p)
    assert infinite_cover_possible(mask([0, 1, 2, 3, 5]))
    p, w = mask([0, 1, 2, 4, 5]), mask([0, 1, 2])
    assert coprime(p) and odd_mass(p) == 3
    assert mul(p, w).bit_count() + mul(rev(p), w).bit_count() == 6
    for r in range(6, 19):
        packs = {0}
        for t in orbit(p, r) | orbit(rev(p), r):
            packs |= {s | t for s in packs if not s & t}
        assert max(s.bit_count() for s in packs) == 5 * (r // 6)
    print("Odd minima 1, 5 and 3, infinite-tiling controls, sharp packings through period 18")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions to run these checks.")
    cyclic_tests()
    minimum_tests()
    golay_tests()
    packing_tests()
