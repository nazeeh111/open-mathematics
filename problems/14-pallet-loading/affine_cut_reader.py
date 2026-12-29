"""Read a common completion at cap three from the cuts in Theorem 7.3.

CutReader(width, layers, records, advice).bottom(j, x) is a polynomial
bit-time query on a prescribed slot. Pass (e,) for a known empty layer,
or (left, right) for the last reachable extremes in the enlarged graph.
The latter advice is a precondition. Finding or verifying such cuts is
different from reading one slot. No numeric layer bound is expanded in
the reader. Run this file as a program for independent finite checks.
"""
from __future__ import annotations

from collections import Counter, defaultdict
from itertools import combinations
from math import gcd
from typing import Iterable

from affine_projections import Record, legal


def _intersect(r: int, d: int, u: int, e: int) -> tuple[int, int] | None:
    """Return the least residue and period for two simultaneous tests."""
    g = gcd(d, e)
    if (u-r) % g:
        return None
    k = (u-r) // g * pow(d // g, -1, e // g) % (e // g)
    return r + d*k, d * (e // g)


def _subsets(row):
    for size in range(len(row)+1):
        yield from combinations(row, size)


def _pairs(data, n):
    """Signed sums of residue indicators on 0 <= j < n-1, by exact pair."""
    terms = defaultdict(Counter)
    terms[(), ()][0, 1] = 1
    for x, r, d in sorted(data):
        # The same record can contribute in both layers. Shift the condition
        # for j+1 back by one. Each update chooses the record at most once.
        for offset in (0, 1):
            extra = defaultdict(Counter)
            for pair, counts in terms.items():
                side = pair[offset]
                if side and side[-1] == x:
                    continue
                key = (pair[0], side + (x,)) if offset else (side + (x,), pair[1])
                for (u, e), weight in counts.items():
                    meet = _intersect(u, e, (r-offset) % d, d)
                    if meet is not None and meet[0] < n-1:
                        if len(side) >= 3:
                            raise ValueError("cap three exceeded")
                        extra[key][meet] += weight
            for pair, counts in extra.items():
                terms[pair].update(counts)

    # The chosen subsets above include all their supersets. Remove each
    # exact larger pair from every proper pair of subsets, in descending order.
    for a, b in sorted(terms, key=lambda t: -len(t[0])-len(t[1])):
        for u in _subsets(a):
            for v in _subsets(b):
                if (u, v) != (a, b):
                    terms[u, v].subtract(terms[a, b])
    return terms


def _terms(pairs, predicate):
    counts = Counter()
    for (a, b), values in pairs.items():
        if predicate(a, b):
            counts.update(values)
    return tuple((r, d, w) for (r, d), w in counts.items() if w)


def _count(terms, lo, hi):
    if hi <= lo:
        return 0
    return sum(w * ((hi-1-r)//d - (lo-1-r)//d) for r, d, w in terms)


class CutReader:
    def __init__(self, width: int, layers: int, records: Iterable[Record],
                 advice: tuple[int, ...]):
        self.records = tuple(sorted(records))
        if not legal(width, layers, self.records):
            raise ValueError("invalid projection")
        self.layers = layers
        self.advice = advice
        if len(advice) == 1:
            if not 0 <= advice[0] < layers or self.row(advice[0]):
                raise ValueError("not an empty layer")
            return
        if len(advice) != 2 or not all(0 <= x < layers-1 for x in advice):
            raise ValueError("invalid cut indices")
        pairs = _pairs(self.records, layers)
        if _count(_terms(pairs, lambda a, b: not a or not b), 0, layers-1):
            raise ValueError("give a vacant index on an input with an empty layer")
        self.broken = _terms(pairs, lambda a, b: len(a) != 3 or len(b) != 3
                             or abs(a[1] - b[1]) > 1)
        self.sources = [_terms(pairs, lambda a, b: bool(a) and len(b) == 3
                               and abs(a[side] - b[1]) <= 1) for side in (0, -1)]

    def row(self, j):
        return tuple(x for x, r, d in self.records if j % d == r)

    def bit(self, j: int, x: int) -> bool:
        row = self.row(j)
        if not 0 <= j < self.layers or x not in row:
            raise ValueError("not a prescribed slot")
        if len(self.advice) == 1:
            return j < self.advice[0]
        if j == 0 or j == self.layers-1:
            return j == 0
        if row[0] == x:
            return j <= self.advice[0]
        if row[-1] == x:
            return j <= self.advice[1]

        lo, hi = 1, j
        while lo < hi:
            m = (lo + hi) // 2
            if _count(self.broken, m, j):
                lo = m + 1
            else:
                hi = m
        # The earliest interior slot lies at lo. Test possible predecessor
        # layers in [lo-1,j). All slots of layer zero have bit one.
        if lo == 1 and any(abs(y - self.row(1)[1]) <= 1 for y in self.row(0)):
            return True
        return any(_count(terms, max(1, lo-1), min(j, cut+1))
                   for terms, cut in zip(self.sources, self.advice))

    def bottom(self, j: int, x: int) -> int:
        return 3*j - int(not self.bit(j, x))


def _tests():
    from random import Random
    from audit_affine_projections import explicit, members
    from audit_bounded_readers import thin_reader

    rng = Random(225177)
    total = feasible = queries = 0
    masks = [m for m in range(1, 1 << 7) if not m & (m << 1) and m.bit_count() <= 3]
    for _ in range(180):
        n = rng.randrange(2, 13)
        rows = tuple(rng.choice(masks) for j in range(n))
        # Merge starts which recur on a whole progression. Some remaining
        # records use periods larger than the actual layer count.
        work = list(rows)
        data = []
        for d in (2, 3, 4, 5, 6):
            for r in range(min(d, n-d)):
                for x in members(work[r]):
                    if all(work[j] & (1 << x) for j in range(r, n, d)):
                        data.append((x, r, d))
                        for j in range(r, n, d):
                            work[j] ^= 1 << x
        data.extend((x, j, n + rng.randrange(7))
                    for j, m in enumerate(work) for x in members(m))
        assert explicit(8, n, data) == list(rows)
        expected = thin_reader(rows)
        total += 1
        if expected is None:
            continue
        feasible += 1
        cuts = tuple(max(j for j, m in enumerate(rows)
                         if expected[j] & (1 << tuple(members(m))[side]))
                     for side in (0, -1))
        reader = CutReader(8, n, data, cuts)
        for j, m in enumerate(rows):
            for x in members(m):
                assert reader.bit(j, x) == bool(expected[j] & (1 << x))
                queries += 1
    print("compressed cuts: inputs, feasible, individual queries", total, feasible, queries)

    empty = CutReader(2, 10, [(0, 0, 2)], (3,))
    assert empty.bottom(2, 0) == 6 and empty.bottom(4, 0) == 11
    for data in ([(x, 0, 7) for x in (0, 2, 4, 6)], [(0, 0, 1), (1, 0, 1)]):
        try:
            CutReader(8, 10, data, (0, 0))
        except ValueError:
            pass
        else:
            raise AssertionError("malformed input accepted")

    # Every interior layer has starts 0,2,4 except the halfway layer,
    # where {1,4} transmits the left bit to the middle for the first time.
    m = 97
    n = 1 << m
    k = n // 2
    data = [(0, 0, n), (1, k, n), (4, k, n), (4, n-1, n)]
    for x in (0, 2, 4):
        data.extend((x, 1 << i, 2 << i) for i in range(1, m-1))
        data.extend((x, (1 << i) - 1, 2 << i) for i in range(1, m))
    reader = CutReader(6, n, data, (n-2, 0))
    for j in (1, 2, 3, k-2, k-1, k+1, k+2, n-3, n-2):
        assert reader.bottom(j, 0) == 3*j
        assert reader.bottom(j, 2) == 3*j - (j < k)
        assert reader.bottom(j, 4) == 3*j - 1
    assert reader.bottom(k, 1) == 3*k and reader.bottom(k, 4) == 3*k-1
    assert reader.bottom(0, 0) == 0 and reader.bottom(n-1, 4) == 3*(n-1)-1
    print("compressed cuts: 2^97 layers, records, queries", len(data), 31)


if __name__ == "__main__":
    _tests()
    print("All checks passed.")
