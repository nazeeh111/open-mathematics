"""Exact and weak simulation for a known tree, plus independent truth-table checks.

Use integer additive slack g and rational relative slack h. The exact algorithm
also accepts a prime characteristic. The verification run needs no network.
"""
from collections import Counter
from fractions import Fraction
from math import isqrt
from pathlib import Path
from random import Random
import json
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "degree-splits" / "code"))
from compiler import expand, measure, query, restrict, signed_product  # noqa: E402


def cutoff(h, g, size):
    return size + g + h.numerator * size // h.denominator


def phase_count(depth, h, g, r):
    steps, limit = 0, r + 1
    while depth >= limit:
        limit = cutoff(h, g, limit) + 1
        steps += 1
    return steps


def simulate(tree, h=0, g=0, r=0, char=0):
    """Return (output, number of simulated tests skipped).

    A leaf is 0 or 1. A node (i,l,u) uses bit i. r=0 requests exact
    computation. Positive r permits up to r final tests of a signed parity.
    """
    h = Fraction(h)
    if not 0 <= h <= 1 or not all(isinstance(x, int) and x >= 0 for x in (g, r, char)):
        raise ValueError("need 0 <= h <= 1 and nonnegative integers g, r and char")
    if char and (r or char == 1 or any(char % p == 0 for p in range(2, isqrt(char)+1))):
        raise ValueError("use a prime only for exact computation")
    skipped = 0

    def polynomial(t):
        p = expand(t)
        if not char:
            return p
        return {i: c % char for i, c in p.items() if c % char}

    def restart(actual):
        p = polynomial(actual)
        d = max(map(int.bit_count, p), default=0)
        if not d:
            return p.get(0, 0)
        if d <= r:
            a = min(m for m in p if m.bit_count() == d)
            return signed_product(a, p[a] > 0)
        k = max(1, -((g-d)*h.denominator // (h.numerator+h.denominator)))
        return phase(actual, actual, k)

    def phase(actual, other, k):
        nonlocal skipped
        p = polynomial(actual)
        high = {s: c for s, c in p.items() if s.bit_count() >= k}
        assert high == {s: c for s, c in polynomial(other).items() if s.bit_count() >= k}
        if not high:
            return restart(actual)
        i = other[0]
        if not any((1 << i) & s for s in high):
            skipped += 1
            return phase(actual, restrict(other, i, 0), k)
        return (i, *(phase(restrict(actual, i, bit), restrict(other, i, bit), k)
                     for bit in (0, 1)))

    return restart(tree), skipped


def mobius(values, char):
    """Independent coefficient reconstruction, little-endian input order."""
    a = list(values)
    for i in range((len(a)-1).bit_length()):
        for v in range(len(a)):
            if (1 << i) & v:
                a[v] -= a[v ^ (1 << i)]
    return [s for s, c in enumerate(a) if (c % char if char else c)]


def audit(t, variables, values, h, g, r, char, counts):
    if not isinstance(t, tuple):
        return sum(t == v for v in values)
    i, left, right = t
    j = variables.index(i)
    mask, rest = 1 << j, variables[:j] + variables[j+1:]
    terms = mobius(values, char)
    d = max(map(int.bit_count, terms), default=0)
    if not any(s & mask and cutoff(h, g, s.bit_count()) >= d for s in terms):
        assert measure(t)[0] <= r
        counts["nodes_needing_tail"] += 1
    counts["verified_nodes"] += 1
    return sum(audit(child, rest, [v for x, v in enumerate(values) if bool(x & mask) == bool(bit)],
                     h, g, r, char, counts) for bit, child in enumerate((left, right)))


def experiments():
    if not __debug__:
        raise RuntimeError("enable assertions")
    rng = Random(101177)
    counts = Counter()

    def verify(t, n):
        d, _ = measure(t)
        values = [query(t, x) for x in range(1 << n)]
        for h, g in ((0, 0), (0, 1), (Fraction(1, 3), 0), (Fraction(2, 5), 1), (1, 0)):
            h = Fraction(h)
            for r, char in ((0, 0), (0, 2), (0, 3), (0, 5), (1, 0), (2, 0), (3, 0)):
                u, skipped = simulate(t, h, g, r, char)
                depth, leaves = measure(u)
                assert depth <= min(n, r + d * phase_count(d, h, g, r))
                assert leaves <= 2**depth
                correct = audit(u, tuple(range(n)), values, h, g, r, char, counts)
                assert correct == sum(query(u, x) == v for x, v in enumerate(values))
                if r:
                    assert (2*correct-len(values))*(1 << r) >= 2*len(values)
                else:
                    assert correct == len(values)
                counts["predictions"] += len(values)
                counts["simulations"] += 1
                counts["skipped_tests"] += skipped

    def full(a, i=0):
        if len(a) == 1:
            return a[0]
        return i, full(a[::2], i+1), full(a[1::2], i+1)

    for bits in range(256):
        verify(full([(bits >> i) & 1 for i in range(8)]), 3)
    counts["three_bit_functions"] = 256

    def sampled(n, d):
        if d == 0 or rng.randrange(11) == 0:
            return rng.randrange(2)
        return rng.randrange(n), sampled(n, d-1), sampled(n, d-1)

    for i in range(64):
        n = 4 + i % 4
        verify(sampled(n, n+1), n)
        counts["random_trees"] += 1
    assert counts["skipped_tests"] and counts["nodes_needing_tail"]
    return dict(counts)


if __name__ == "__main__":
    print(json.dumps(experiments(), indent=2, sort_keys=True))
