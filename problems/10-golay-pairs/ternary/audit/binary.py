#!/usr/bin/env python3
"""Checks of signs, ordinary lags, congruences, and orientation for §§6–7.

Use the normalized lag records checked by fast.py.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path
from windows import blocks, occupied, rows

HERE = Path(__file__).resolve().parents[1] / "records"
if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def unpack(x):
    return tuple({"+": 1, "-": -1, "0": 0}[c] for c in x)


def neg(x):
    return tuple(-c for c in x)


def lags(x):
    return tuple(sum(a*b for a, b in zip(x, x[k:])) for k in range(1, len(x)))


def check_binary(f):
    x, y = f
    n = len(x)
    assert n == len(y) and set(x+y) <= {-1, 1}
    # (2n-2k) signs at lag k sum to zero precisely when n-k differ.
    p, q = [sum(1 << i for i, c in enumerate(w) if c < 0) for w in f]
    for k in range(1, n):
        mask = (1 << (n-k)) - 1
        assert ((p ^ (p >> k)) & mask).bit_count() + ((q ^ (q >> k)) & mask).bit_count() == n-k


@cache
def inputs(n):
    out = set()
    for line in (HERE / f"normalized-{n}.tsv").read_text().splitlines():
        x, y = map(unpack, line.split())
        assert x[0] == y[0] == 1 and len(x) == n
        assert lags(x) == neg(lags(y))
        for u, v in product((x, neg(x)), (y, neg(y))):
            out.add((u, v))
    assert len(out) == 4 * len((HERE / f"normalized-{n}.tsv").read_text().splitlines())
    return sorted(out)


@cache
def signings(s):
    # Both initial signs positive. Exhaust the sign lists on each fixed
    # support independently, then equate opposite ordinary lag vectors.
    a = sorted(occupied(s))
    by_lag = defaultdict(list)
    for signs in product((1, -1), repeat=len(a)-1):
        x = [0] * len(s)
        for i, c in zip(a, (1,) + signs):
            x[i] = c
        by_lag[lags(x)].append(tuple(x))
    return by_lag


def matching(a, b):
    idx = signings(b)
    return [(x, y) for lag, xs in signings(a).items()
            for x in xs for y in idx.get(neg(lag), ())]


def check_catalog():
    counts = Counter()
    for item in rows():
        x, y = item["row1"], item["row2"]
        mt = matching(x, y)
        assert (unpack(x), unpack(y)) in mt
        assert len(mt) == int(item["positive_endpoint_signings"])
        counts[int(item["weight"])] += len(mt)
    print("Fixed-support counts with both initial signs positive", dict(counts), flush=True)


def combine(x, y, sign=1):
    assert len(x) == len(y)
    return tuple(u + sign*v for u, v in zip(x, y))


def small_factors():
    raw = rows()[11]
    a, b = raw["row1"], raw["row2"]
    assert len(occupied(a)) == 9 and len(occupied(b)) == 4
    assert occupied(a) == occupied(a[::-1]) and occupied(b) != occupied(b[::-1])
    factors = {}
    for second in (b, b[::-1]):
        ways = list(blocks(a, second))
        assert len(ways) == 1
        (g, s, x, y), = ways
        assert g == 1
        matches = matching(a, second)
        assert len(matches) == 2
        for p, q in matches:
            p = p + (0,)*s
            for v in (q, neg(q)):
                v = (0,)*s + v
                for u, r in ((p, v), (v, p)):
                    A, B = combine(u, r), combine(u, r, -1)
                    assert lags(A) == neg(lags(B))
                    assert gcd(*(i for i, c in enumerate(A) if c)) == 1
                    assert all(abs(a0) == abs(b0) for a0, b0 in zip(A, B))
                    assert (A, B) not in factors
                    factors[A, B] = (x, y)
    assert len(factors) == 16
    return factors


def arrays(h, ell):
    points = list(product(range(h), range(ell)))
    pairs = defaultdict(list)
    for i, j in combinations(range(len(points)), 2):
        a, b = points[i]
        c, d = points[j]
        pairs[c-a, d-b].append((i, j))
    grouped = defaultdict(list)
    for word in product((1, -1), repeat=len(points)):
        key = tuple(sum(word[i]*word[j] for i, j in edges) for edges in pairs.values())
        grouped[key].append(word)
    return [(p, q) for key, ps in grouped.items() for p in ps for q in grouped.get(neg(key), ())]


def generate(factors, h, ell):
    # At each outer position, place one whole copy of H or H-perp.
    n = 26*h*ell
    signs = arrays(h, ell)
    bases = [i+26*h*j for i in range(h) for j in range(ell)]
    for (a, b), (x, y) in factors.items():
        for p, q in signs:
            X, Y = [0]*n, [0]*n
            for i, (u, v) in enumerate(zip(a, b)):
                if not u:
                    continue
                for j, offset in enumerate(bases):
                    l = offset+h*(x+i)
                    r = offset+h*(y+len(a)-1-i)
                    assert l != r and not any([X[l], X[r], Y[l], Y[r]])
                    X[l], Y[l] = p[j]*u, p[j]*v
                    X[r], Y[r] = -q[j]*v, q[j]*u
            ans = tuple(X), tuple(Y)
            check_binary(ans)
            yield ans


def divide_series(f, d, length):
    # Since the binary constant coefficient of X is ±1, Y/X exists as
    # a formal series even over a composite modulus. Direct triangular solve.
    x, y = f
    assert x[0] in (-1, 1)
    out = []
    for i in range(length):
        c = y[i] if i < len(y) else 0
        c -= sum(x[j]*out[i-j] for j in range(1, min(i+1, len(x))))
        out.append((c*x[0]) % d)
    return tuple(out)


def dilate(f, h):
    return tuple(tuple(w[i//h] if not i % h else 0 for i in range(1+(len(w)-1)*h)) for w in f)


def divisors(k):
    return [i for i in range(1, k+1) if not k % i]


@cache
def seed_test(n, d):
    # All determinant coefficients are checked by equality of truncated
    # ratios through the largest possible degree of the determinant.
    assert d in (5, 13) and not n % (2*d)
    k = n//(2*d)
    length = n + (2*d-1)*k
    idx = defaultdict(list)
    for h in divisors(k):
        for seed in inputs(2*d):
            key = divide_series(dilate(seed, h), d, length)
            idx[key].append((h, seed))
    return length, idx


def hits(f, d):
    size, idx = seed_test(len(f[0]), d)
    return idx.get(divide_series(f, d, size), ())


def count_test():
    factors = small_factors()
    for k in (1, 2, 4):
        found = {}
        for h in divisors(k):
            for f in generate(factors, h, k//h):
                assert f not in found
                found[f] = h
                seeds = hits(f, 13)
                assert len(seeds) == 4 and {i for i, seed in seeds} == {h}
        if k == 1:
            assert set(found) == set(inputs(26))
        print("Length", 26*k, "distinct outputs by h", dict(Counter(found.values())),
              "with four matching seeds each", flush=True)


def flip(f):
    return f[0], f[1][::-1]


def halve(f):
    # Keep original exponents. Reflect exactly in the current support.
    x, y = f
    s = {i for i, c in enumerate(x) if c}
    assert s == {i for i, c in enumerate(y) if c}
    t = min(s) + max(s)
    if len(s) == 1 or s != {t-i for i in s}:
        return
    a, b = [0]*len(x), [0]*len(y)
    for i in s:
        a[i] = (x[i] - y[t-i])//2
        b[i] = (y[i] + x[t-i])//2
    assert all(abs(c) == abs(d) for c, d in zip(a, b))
    assert 2*sum(abs(c) for c in a) == len(s)
    assert all(x[i] == a[i]+b[t-i] and y[i] == b[i]-a[t-i] for i in s)
    return tuple(a), tuple(b)


def steps(f, a):
    w = f
    for j in range(a):
        w = halve(w)
        if w is None:
            return j
    return a


def compose(f, g):
    # Actual products of binary input pairs with one outer row reversed
    # spatially by H-perp. The second row of the quotient carries the shift.
    x, y = f
    u, v = g
    xx, yy = [], []
    for p, q in zip(u, v):
        if p == q:
            xx.extend(p*c for c in x)
            yy.extend(p*c for c in y)
        else:
            xx.extend(-p*c for c in y[::-1])
            yy.extend(p*c for c in x[::-1])
    pair = tuple(xx), tuple(yy)
    check_binary(pair)
    return pair


def sample(pairs, n):
    return pairs[::max(1, len(pairs)//n)][:n]


def products(p, q):
    both = set()
    for f, g in product(sample(inputs(p), 7), sample(inputs(q), 7)):
        pair = compose(f, g)
        both.update((pair, flip(pair), pair[::-1], flip(pair[::-1])))
    return both


def concat(f):
    x, y = f
    return x+y, x+neg(y)


def symmetry_tests():
    for d in (5, 13):
        base = set(inputs(2*d))
        for a in range(1, 6):
            if a == 2 and d == 5:
                base = set(inputs(20))
            tally = Counter()
            for f in sorted(base):
                r = steps(f, a)
                short = hits(f, d)
                assert (r == a) == bool(short)
                tally[r] += 1
            print("Successive symmetry tests n", 2**a*d, "by steps", dict(tally), flush=True)
            doubled = set()
            for f in sample(sorted(base), 12):
                for g in (concat(f), compose(f, ((1, 1), (1, -1))),
                          compose(((1, 1), (1, -1)), f)):
                    doubled.update((g, flip(g)))
            base = doubled


def twenty_tests():
    # Test all starting orientations at d=5 and 13 in a varied sample
    # using independent length-10 and length-26 seed sets.
    for d in (5, 13):
        pairs = products(10, 2*d) | products(2*d, 10)
        tally = Counter()
        for f in pairs:
            left = bool(hits(f, d))
            same = bool(hits(f, 5))
            right = bool(hits(flip(f), 5))
            assert left == right
            tally[left, same] += 1
        print("20d, d", d, "sample indexed by (M_d(F), M_5(F))", dict(tally), flush=True)


if __name__ == "__main__":
    check_catalog()
    count_test()
    symmetry_tests()
    twenty_tests()
