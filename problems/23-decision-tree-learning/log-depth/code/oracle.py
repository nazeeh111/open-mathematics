"""Public evaluator, depth-bounded cover evaluator and extraction.

All tests take fresh coordinate indices. The evaluator receiving a
cover uses a callback that can read only one bit at a time.
"""
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
import sys

from batch import Batch, bits, field, read, require

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "direct" / "code"))
from local_tests import Cover
from pointers import Oracle


class Gated:
    def __init__(self, raw, listed, sizes, h=None):
        self.raw = raw
        self.listed = tuple(sorted(set(listed)))
        if not self.listed or not set(self.listed) <= set(range(raw.cover.rows)):
            raise ValueError("invalid list")
        self.owner = [min(set(self.listed) & a) for a in raw.cover.members]
        self.sizes = tuple(sizes)
        if not self.sizes:
            raise ValueError("at least one level needed")
        self.signals = sum(q*q * ((len(self.listed)-1)//(q*q//2)+1) for q in sizes)
        self.h = (16*self.signals-1).bit_length() if h is None else h
        self.levels = []
        self.layout = []
        self.batches = []
        self.pivotal = []
        start = raw.dim
        for q in self.sizes:
            owners = {}
            level = []
            cap = q*q//2
            for j in range(0, len(self.listed), cap):
                group = Batch(q, self.h, self.listed[j:j+cap], start)
                start = group.end
                for r in group.owners:
                    owners[r] = group
                level.append(group)
                self.batches.append(group)
                self.pivotal.extend(field(group.signal(a), 2*self.h) for a in range(q*q))
            self.levels.append(level)
            self.layout.append(owners)
        require(len(self.pivotal) == self.signals, "signal count")
        if len(self.levels[-1]) != 1:
            raise ValueError("last level must have a single batch")
        self.z = start
        self.width = self.raw.width+sum(level[0].width for level in self.levels)
        self.dim = self.z+1+self.width
        # Each element needs all its owner's tests, and only one element
        # can succeed. This computes the threshold without a truth table.
        self.mass = (sum(Q(1, 1 << mask.bit_count()) for mask, _ in raw.terms)
                     * prod(level[0].prior() for level in self.levels))
        m = self.mass * (1 << self.width)
        require(m.denominator == 1 and 0 <= self.mass <= 1, "nonintegral threshold")
        self.cut = (1 << self.width)-int(m)

    def raw_value(self, x):
        active = set(self.listed)
        for level in self.levels:
            active &= {batch.public(x) for batch in level}
        return int(any(self.owner[j] in active for j in self.raw.direct(x)))

    def __call__(self, x):
        if (x >> self.z) & 1:
            y = (x >> (self.z+1)) & ((1 << self.width)-1)
            return int(y < self.cut)
        return self.raw_value(x)

    def depth_bound(self, k):
        bound = k + self.raw.p*self.raw.b
        survivors = self.raw.p
        for level in self.levels:
            bound += survivors * level[0].width
            survivors = len(level)
        return 1 + max(self.width, bound+self.raw.b+self.raw.width)

    def predict(self, selection, ask, trace=None):
        if self.raw.cover.missed(selection) or not set(selection) <= set(range(self.raw.cover.rows)):
            raise ValueError("not a cover")
        if ask(self.z):
            return int(read(ask, self.z+1, self.width) < self.cut)
        # First list. Iterating indices in sorted order makes the row
        # already in a cluster the smaller endpoint of each comparison.
        survivors = {}
        for r in sorted(set(selection)):
            c = r//self.raw.cluster
            if c not in survivors or ask(self.raw.index[survivors[c], r]):
                survivors[c] = r

        def label(r):
            return read(ask, self.raw.b*r, self.raw.b)
        proposals = {label(r) for r in survivors.values()}
        live = {self.owner[j] for j in proposals if j < len(self.owner)}
        if trace is not None:
            trace.append(len(live))
        for layout, batches in zip(self.layout, self.levels):
            live = {r for r in sorted(live) if layout[r].passes(r, ask)}
            require(len(live) <= len(batches), "too many passed owners")
            if trace is not None:
                trace.append(len(live))
        if not live:
            return 0
        r, = live
        j = label(r)
        if j >= len(self.owner) or self.owner[j] != r:
            return 0
        mask, word = self.raw.terms[j]
        return int(all(ask(i) == ((word >> i) & 1) for i in bits(mask)))

    def charge(self, pivots):
        out = set(self.raw.charge(pivots & ((1 << self.raw.dim)-1)))
        for group in self.batches:
            out |= group.charged(pivots)
        require(len(out) <= 2*pivots.bit_count(), "too many rows charged")
        return frozenset(out)

    def force(self, j, pivots=0, zeros=frozenset()):
        """zeros stores absolute first-bit positions of protected signals."""
        require(not self.raw.cover.members[j] & self.charge(pivots), "covered")
        mask, value = self.raw.terms[j]
        r = self.owner[j]
        for layout in self.layout:
            batch = layout[r]
            frozen = {a for a in range(batch.q**2) if batch.signal(a) in zeros}
            m, v = batch.force(r, pivots, frozen)
            require(not m & mask, "overlapping bits")
            mask |= m
            value |= v
        require(not mask & pivots and mask.bit_count() <= self.width, "invalid support")
        return mask, value

    def dnf(self):
        for j, (m0, v0) in enumerate(self.raw.terms):
            r = self.owner[j]
            for terms in product(*(layout[r].expansion(r) for layout in self.layout)):
                mask, value = m0 | (1 << self.z), v0
                for m, v in terms:
                    require(not mask & m, "term intersection")
                    mask |= m
                    value |= v
                yield mask, value
        z = 1 << self.z
        if self.cut == 1 << self.width:
            yield z, z
            return
        for pos in bits(self.cut):
            # Equal on every more significant bit, smaller at pos.
            a = self.z+1
            mask = field(a+pos, self.width-pos)
            value = mask & (self.cut << a) & ~(1 << (a+pos))
            yield mask|z, value|z


def fixture(rows=6, cluster=2, sizes=(2, 4, 4), h=None):
    # Repeated owners and many names with overlapping incidence. Includes
    # singletons for every row, so the full row set is a valid cover.
    members = [frozenset([i]) for i in range(rows)]
    members += [frozenset([i, (i+1) % rows]) for i in range(rows)]
    return Gated(Oracle(Cover(rows, tuple(members)), cluster), range(rows), sizes, h)
