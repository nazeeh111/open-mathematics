"""Verification of two levels with small batches and literal slot names.

This file deliberately scales down the gate parameters. The same passes
and pruning routines are used on actual bits in both its levels. Raw
pointers and comparison outcomes use the direct SAT paper's convention.
"""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import sys

from cyclic import Batch, bits, field, read, require

sys.path.insert(0, str(Path(__file__).resolve().parents[2]/"direct"/"code"))
from local_tests import Cover
from pointers import Oracle


class Need(Exception):
    pass


def paths(test, first=0, value=0):
    """Compile a read-once decision path, caching prior answers."""
    def ask(i):
        if not first >> i & 1:
            raise Need(i)
        return (value >> i) & 1
    try:
        if test(ask):
            yield first, value
    except Need as need:
        bit = 1 << need.args[0]
        yield from paths(test, first | bit, value)
        yield from paths(test, first | bit, value | bit)


def terms(batch, r):
    return tuple(paths(lambda ask: batch.passes(r, ask)))


def prior(entry):
    return sum(Q(1, 1 << m.bit_count()) for m, x in entry)


def incompatible(terms):
    for j, (a, x) in enumerate(terms):
        require(not x & ~a, "noncanonical term")
        for i in range(j):
            b, y = terms[i]
            require(a & b & (x ^ y), "overlap")


class Screened:
    """Two-level public oracle, a compiler for a given cover, and charges."""
    def __init__(self, raw, listed, p, q, slots, t, early_cap, final_cap,
                 ratio=64, keep_terms=False):
        owners = sorted(set(listed))
        self.listed = owners
        self.raw = raw
        self.owner = [min(a & set(owners)) for a in raw.cover.members]
        self.early = []
        self.where = {}
        start = raw.dim
        for j in range(0, len(owners), slots):
            batch = Batch(p, owners[j:j+slots], start, t, early_cap, ratio)
            self.early.append(batch)
            for r in batch.slots:
                self.where[r] = batch
            start = batch.end
        self.final = Batch(q, owners, start, 0, final_cap, ratio)
        self.guard = self.final.end
        self.length = q//2
        self.z = self.guard+self.length
        self.guard_mask = field(self.guard, self.length)
        self.width = raw.width+self.early[0].cost+self.final.cost+self.length
        self.dim = self.z+1+(self.width-self.length)
        # In these fixtures the names are literal. For a given private
        # choice all sources are equiprobable, but cap effects may depend
        # on direction. Count all bucket patterns without symmetry assumptions.
        self.early_terms = {}
        self.final_terms = {}
        if keep_terms:
            for r in owners:
                self.early_terms[r] = terms(self.where[r], r)
                self.final_terms[r] = terms(self.final, r)
        memo = {}

        def mass(b):
            key = b.a, b.name, b.t, b.cap, b.ratio
            if key not in memo:
                require(b.a < 128, "literal names required here")
                sample = next(iter(b.slots))
                table = self.final_terms if b is self.final else self.early_terms
                memo[key] = prior(table.get(sample) or terms(b, sample))
            return memo[key]
        self.mass = (1-Q(1, 1 << self.length))*sum(
            Q(1, 1 << m.bit_count())*mass(self.where[r])*mass(self.final)
            for (m, _), r in zip(raw.terms, self.owner))
        cut = self.mass*(1 << self.width)
        require(cut.denominator == 1 and 0 <= cut <= 1 << (self.width-self.length),
                "balance threshold")
        self.cut = int(cut)

    def switched(self, x):
        guard = x & self.guard_mask == self.guard_mask
        if (x >> self.z) & 1:
            return int(not guard or ((x >> (self.z+1)) & field(0, self.width-self.length)) >= self.cut)
        if guard:
            return 0
        active = self.final.public(x)
        return int(any(self.owner[j] in active and self.owner[j] in self.where[self.owner[j]].public(x)
                       for j in self.raw.direct(x)))

    def realize(self, selected, ask, trace):
        if self.raw.cover.missed(selected) or not set(selected) <= set(range(self.raw.cover.rows)):
            raise ValueError("invalid cover")
        branch = ask(self.z)
        guard = all(ask(self.guard+i) for i in range(self.length))
        if branch:
            return int(not guard or read(ask, self.z+1, self.width-self.length) >= self.cut)
        if guard:
            return 0
        rows = {}
        for r in sorted(set(selected)):
            k = r//self.raw.cluster
            if k not in rows or ask(self.raw.index[rows[k], r]):
                rows[k] = r
        names = {read(ask, r*self.raw.b, self.raw.b) for r in rows.values()}
        live = {self.owner[i] for i in names if i < len(self.owner)}
        trace.append(len(live))
        after = []
        for a in self.early:
            after.extend(a.screen([r for r in a.slots if r in live], ask))
        trace.append(len(after))
        winners = [r for r in after if self.final.passes(r, ask)]
        trace.append(len(winners))
        require(len(winners) <= 1, "two winners")
        if not winners:
            return 0
        r, = winners
        if not self.where[r].passes(r, ask):
            return 0
        i = read(ask, r*self.raw.b, self.raw.b)
        if i >= len(self.owner) or self.owner[i] != r:
            return 0
        m, v = self.raw.terms[i]
        return int(all(ask(j) == ((v >> j) & 1) for j in bits(m)))

    def depth(self, k):
        a = self.early[0]
        size = k + self.length + self.raw.p*(self.raw.b+a.log+a.name+a.a)
        size += len(self.early)*(2*a.t+1)*self.final.cost + a.cost
        return 1+max(self.width, size+self.raw.b+self.raw.width)

    def charged(self, pivots):
        charged = set(self.raw.charge(pivots & field(0, self.raw.dim)))
        for a in self.early+[self.final]:
            for r in a.slots:
                if field(a.private(r), a.log) & pivots:
                    charged.add(r)
            if a is not self.final:
                if (pivots & field(a.start, a.first-a.start)).bit_count() >= len(a.slots):
                    charged.update(a.slots)
        require(len(charged) <= 2*pivots.bit_count(), "charge")
        return charged

    def force(self, i, pivots):
        """Only on the small cases with completely free selected words."""
        require(not self.raw.cover.members[i] & self.charged(pivots), "already covered")
        m, v = self.raw.terms[i]
        r = self.owner[i]
        for a in self.where[r], self.final:
            j = next(j for j in range(a.a)
                     if not field(a.data(j), a.a+a.name) & pivots)
            m |= field(a.data(j), a.a+a.name) | field(a.private(r), a.log)
            v |= a.word(r, j)
        require(not m & pivots, "pivot used to force")
        return m, v

    def dnf(self):
        z = 1 << self.z
        guards = []
        for k in range(self.length):
            prefix = field(self.guard, k)
            mask = prefix | (1 << (self.guard+k))
            guards.append((mask, prefix))
            yield z | mask, z | prefix
        for i, (m, value) in enumerate(self.raw.terms):
            r = self.owner[i]
            for (a, u), (b, v), (c, y) in product(guards,
                    self.early_terms[r], self.final_terms[r]):
                yield m | z | a | b | c, value | u | v | y
        threshold = self.width-self.length
        if self.cut < 1 << threshold:
            # All guard bits high and the y value at least cut.
            both = z | self.guard_mask
            for k in range(threshold):
                if not ((self.cut >> k) & 1):
                    prefix = field(k, threshold-k)
                    yield both | (prefix << (self.z+1)), (
                        both | (((self.cut & prefix) | (1 << k)) << (self.z+1)))
            yield both | field(self.z+1, threshold), both | (self.cut << (self.z+1))


def toy(rows, cluster, p, q, slots, t, early_cap, final_cap, ratio=64, keep_terms=False):
    members = [frozenset([r]) for r in range(rows)]
    members += [frozenset([r, (r+1) % rows]) for r in range(rows)]
    raw = Oracle(Cover(rows, tuple(members)), cluster)
    return Screened(raw, range(rows), p, q, slots, t, early_cap, final_cap, ratio, keep_terms)
