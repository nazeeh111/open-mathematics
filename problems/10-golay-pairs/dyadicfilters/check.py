#!/usr/bin/env python3
"""Tests of the dyadic rotation classification using exact integer arithmetic."""
from collections import defaultdict, Counter
from itertools import permutations, combinations, product
from math import comb, factorial, gcd


def ten():
    for a, d, b in [(3, 1, 4), (4, 1, 3), (1, 3, 2), (2, 3, 1)]:
        for x, y, w in product([-1, 1], repeat=3):
            yield ((a, x, 1), (d, y, 2), (d, x if d == 1 else -x, 1), (b, w, 1))


def lists(a, b):
    """Choose digit order in the product and the significance order separately."""
    choices = {2: [((1, x, 1),) for x in (-1, 1)], 10: list(ten())}
    indices = range(a+b)
    for selected in combinations(indices, b):
        sizes = [10 if i in selected else 2 for i in indices]
        for order in permutations(indices):
            steps = [0]*len(sizes)
            n = 1
            for i in order:
                steps[i] = n
                n *= sizes[i]
            for choice in product(*(choices[d] for d in sizes)):
                yield tuple((h*gap, x, y) for h, block in zip(steps, choice)
                            for gap, x, y in block)


def encode(v):
    assert v[0] == 1 and set(v) <= {-1, 1}
    return sum(1 << i for i, x in enumerate(v) if x == -1)


def decode(v, n):
    return [1-2*((v >> i) & 1) for i in range(n)]


def autocorr(w, n):
    # Store the Hamming distances. The actual lag sums are n-k minus twice the entry.
    return bytes(((w ^ (w >> k)) & ((1 << (n-k))-1)).bit_count() for k in range(1, n))


def pair(x, y, n):
    assert 0 <= x < 1 << n and 0 <= y < 1 << n
    return all(p+q == n-k for k, (p, q) in enumerate(zip(autocorr(x, n), autocorr(y, n)), 1))


def synthesize(stages):
    """Clear denominators in the whole column, then divide once."""
    u, v, den = [1], [0], 1
    for delay, a, b in reversed(stages):
        f, g = zip(*[(b*x-a*y, a*x+b*y) for x, y in zip(u, v)])
        u, v = list(f)+[0]*delay, [0]*delay+list(g)
        den *= b
    assert all(abs(x)+abs(y) == den for x, y in zip(u, v))
    x = encode([(x+y)//den for x, y in zip(u, v)])
    y = encode([(x-y)//den for x, y in zip(u, v)])
    assert pair(x, y, len(u))
    return x, y


def recover(x, y, n):
    """Peel one position at a time. Cancel common integer factors at each step."""
    a, b = decode(x, n), decode(y, n)
    f = [i+j for i, j in zip(a, b)]
    g = [i-j for i, j in zip(a, b)]
    stages = []
    delay = 0
    for _ in range(n-1):
        assert f[0] > 0 and g[0] == f[-1] == 0
        v, u = f[0], g[1]
        d = gcd(v, u)
        v, u = v//d, u//d
        delay += 1
        if u:
            stages.append((delay, u, v))
            delay = 0
        t, h = zip(*[(v*i+u*j, v*j-u*i) for i, j in zip(f, g[1:])])
        common = gcd(*t, *h)
        f, g = [z//common for z in t], [z//common for z in h]
    assert not delay and f[0] > 0 and g[0] == 0
    return tuple(stages)


def exhaustive(n):
    """All normalized ordered pairs by matching exact autocorrelations."""
    counts = {i for i in range(n) if any((n-2*i)**2+(n-2*j)**2 == 2*n for j in range(n))}
    idx = defaultdict(list)
    for x in range(0, 1 << n, 2):
        if x.bit_count() in counts:
            idx[autocorr(x, n)].append(x)
    for p, rows in idx.items():
        q = bytes(n-k-u for k, u in enumerate(p, 1))
        for x, y in product(rows, idx.get(q, [])):
            assert pair(x, y, n)
            yield x, y


def count(a, b):
    return (2**a)*(32**b)*comb(a+b, b)*factorial(a+b)


def test(a, b):
    n = 2**a*10**b
    out = set()
    for t in lists(a, b):
        assert sum(j for j, u, v in t) == n-1
        x, y = synthesize(t)
        assert (x, y) not in out and recover(x, y, n) == t
        out.add((x, y))
    assert len(out) == count(a, b)
    if n <= 20:
        dyadic, poles = set(), Counter()
        for x, y in exhaustive(n):
            t = recover(x, y, n)
            assert synthesize(t) == (x, y)
            den = tuple(q for _, p, q in t if q & (q-1))
            if not den:
                dyadic.add((x, y))
            else:
                poles[den] += 1
        assert dyadic == out
        print(n, 'dyadic', len(out), 'other denominators', sorted(poles.items()), flush=True)
    else:
        print(n, 'constructed and inverted', len(out), flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for a, b in [(0, 0), (1, 0), (2, 0), (3, 0), (0, 1), (4, 0),
                 (1, 1), (5, 0), (2, 1), (0, 2)]:
        test(a, b)
