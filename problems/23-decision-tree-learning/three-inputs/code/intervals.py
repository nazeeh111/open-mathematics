"""Projected truth tables and finite covers for simultaneous relevance.

Words are masks of ones. A signed term (b, N) forces b by fixing the
positions of N to b. The two complete signed lists are inputs here.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "weighted-gates" / "code"))
from preferred import reduce_terms
from core import bits, require, run, subs, support


def groups(word):
    """Only candidate supports, never the assignments on all marks."""
    seq = tuple(bits(word))
    for k in range(min(3, len(seq))+1):
        for positions in combinations(seq, k):
            yield sum(positions)


def allowed(terms, marks):
    """Does every assignment of the other slots leave at most three marks live?"""
    if marks.bit_count() <= 3:
        return True
    pos = tuple(c for b, c in terms if b)
    neg = tuple(c for b, c in terms if not b)
    witness = {}
    for i in bits(marks):
        pairs = {(p & ~marks, n & ~marks) for p in pos if p & i
                 for n in neg if p & n == i}
        witness[i] = pairs
    for team in combinations(witness, 4):
        possible = {(0, 0)}
        for i in team:
            possible = {(a | p, b | n) for a, b in possible for p, n in witness[i]
                        if not (a & n or b & p)}
            if not possible:
                break
        if possible:
            return False
    return True


def height(g, d):
    """Compute the minimum height of this expression under the new rule."""
    def visit(t, levels):
        if t.key < 0:
            h = yield visit(t.low, levels)
            env = {i: levels[i] for i in bits(t.exterior())}
            env[-t.key] = h
            return (yield visit(t.high, env))
        if t.key:
            a = yield visit(t.low, levels)
            b = yield visit(t.high, levels)
            return max(levels[t.key], a, b)
        domain = support(t.terms)
        u = max((levels[i] for i in bits(domain)), default=0)
        high = sum(i for i in bits(domain) if levels[i] == u)
        return u+int(domain.bit_count() > d and not allowed(t.terms, high))

    return run(visit(g, {i: 0 for i in bits(support(g.terms))}))


def minimal(terms):
    out = []
    for z in sorted(set(terms), key=lambda x: (x.bit_count(), x)):
        if not any(a & z == a for a in out):
            out.append(z)
    return tuple(out)


def truth(terms, x):
    return any(c & x == c for b, c in terms if b)


def coefficient(terms, word):
    return sum((-1 if (word ^ v).bit_count() % 2 else 1)
               for v in subs(word) if truth(terms, v))


def fractional(items, masks, prices):
    """Integer numerators and one common denominator for a fractional cover.

    An item x is covered by N if x and N are disjoint. Each iteration
    halves the uncovered weight or removes a finished item. Choose the
    maximum weight per unit cost. See the paper for the factor two.
    """
    m = len(items)
    quota = 4*max(1, (m-1).bit_length())
    if not m:
        return {}, quota
    meet = {n: tuple(j for j, x in enumerate(items) if not x & n) for n in masks}
    unit = {n: sum(prices[i] for i in bits(n)) for n in masks}
    power = max(unit.values())
    coins = [1 << (quota-1)]*m
    used = Counter()
    while any(coins):
        def value(n):
            return sum(coins[j] for j in meet[n]) << (power-unit[n])
        pick = max(masks, key=lambda n: (value(n), -n))
        require(value(pick) > 0)
        used[pick] += 1
        for j in meet[pick]:
            coins[j] >>= 1
    require(sum(used.values()) <= quota*m)
    return dict(used), quota


class Cell:
    """All operations concern only the given signed lists."""
    def __init__(self, terms, marks):
        self.terms = terms
        self.marks = marks & support(terms)
        self.side = support(terms) ^ self.marks
        self.top = reduce_terms(terms, self.side, self.side)
        self.bottom = reduce_terms(terms, self.side, 0)
        self.t = support(self.top)
        require(self.t.bit_count() <= 3)
        self.cache = {}

    def row(self, y):
        if y not in self.cache:
            self.cache[y] = reduce_terms(self.terms, self.marks, y)
        return self.cache[y]

    def masks(self):
        """Negative terms for equality to the upper marked function."""
        return minimal(n for sign, p in self.top if sign
                       for b, n in self.row(p) if not b)

    def changes(self, subset):
        """Maximal side words changing this coefficient from its upper value."""
        target = coefficient(self.top, subset)
        rows = tuple(((-1 if (subset ^ y).bit_count() % 2 else 1), self.row(y))
                     for y in subs(subset))
        # Enumerate truth patterns of at most eight increasing rows.
        candidates = set()
        for vals in product((False, True), repeat=len(rows)):
            if sum(w for (w, _), b in zip(rows, vals) if b) == target:
                continue
            zeros = [tuple(n for sign, n in row if not sign)
                     for (_, row), b in zip(rows, vals) if not b]
            for masks in product(*zeros):
                fixed = 0
                for n in masks:
                    fixed |= n
                word = self.side ^ fixed
                if all(not b or truth(row, word) for (_, row), b in zip(rows, vals)):
                    candidates.add(fixed)
        return tuple(self.side ^ w for w in minimal(candidates))

    def conflicts(self):
        """A distinguishing coefficient at least as costly as the upper support.

        Use T, every strict superset, and all supports not contained in T.
        Smaller indices within T need not be examined.
        """
        return {s: points for s in groups(self.marks)
                if (s == self.t or s & ~self.t) and (points := self.changes(s))}

    def switch(self):
        """When conflicts are empty, all rows of variation share a single switch."""
        require(support(self.bottom) == self.t)
        if self.top == self.bottom:
            return None
        for y in subs(self.t):
            if truth(self.top, y) != truth(self.bottom, y):
                return self.row(y)
        raise ValueError("distinct endpoints without a separating row")
