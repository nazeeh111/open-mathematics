"""The two rounds of comparisons in the depth theorem.

The public oracle has no cover. Its decision procedure with a supplied
cover is expressed using a callback for single-bit tests, so even long
paths can be replayed without allocating an exponential decision tree.
"""
from itertools import combinations

from local_tests import Cover
from pointers import bits
from signed import Signed


def restricted(instance, cap, limit):
    """Only tests whose every named block has a light mask."""
    listed = set()
    for b in range(len(instance.blocks)):
        rows = [instance.row(b, j, a) for j in range(instance.length)
                for a in range(instance.alphabet)]
        if len(rows) <= limit:
            raise ValueError("not enough rows to list")
        listed.update(rows[:limit+1])
    tests = tuple(t for t in instance.tests(cap)
                  if all(sum(m.bit_count() for m in masks) <= limit
                         for b, masks in t.blocks) and not instance.locally_possible(t))
    return Cover(instance.rows, tuple(instance.members(t) for t in tests)), listed, tests


class Layered(Signed):
    def __init__(self, raw, listed, bundle_size, batch_size, guard=None):
        if bundle_size < 1 or batch_size < 1:
            raise ValueError("positive capacities required")
        self.raw, self.a, self.f = raw, bundle_size, batch_size
        listed = sorted(set(listed))
        if not set(listed) <= set(range(raw.cover.rows)):
            raise ValueError("invalid row")
        self.bundles = []
        for q in range(raw.p):
            inside = [r for r in listed if r // raw.cluster == q]
            self.bundles.extend(tuple(inside[i:i+self.a])
                                for i in range(0, len(inside), self.a))
        self.loc = {r: j for j, bundle in enumerate(self.bundles) for r in bundle}
        self.owner = tuple(min(rows.intersection(listed)) for rows in raw.cover.members)
        self.group = tuple(self.loc[r] // self.f for r in self.owner)
        self.groups = (len(self.bundles)+self.f-1)//self.f
        self.pairs = [(i, j) for i, j in combinations(range(len(self.bundles)), 2)
                      if i//self.f == j//self.f]
        self.comparison = {pair: raw.dim+j for j, pair in enumerate(self.pairs)}
        self.offset = raw.dim + len(self.pairs)
        self.g = raw.width + self.f + 2*raw.b if guard is None else guard
        if self.g < 1:
            raise ValueError("empty marker")
        self.z = self.offset + self.g*len(self.bundles)
        self.dim = self.z + 1
        self.toggle = (1 << self.dim)-(1 << self.offset)
        self.width = raw.width + self.f + self.g
        self.duels = []
        for j in range(len(self.bundles)):
            m = w = 0
            for (a, b), index in self.comparison.items():
                if j == a or j == b:
                    m |= 1 << index
                    w |= int(j == b) << index
            self.duels.append((m, w))
        self.events = {}
        for j, (mask, word) in enumerate(raw.terms):
            bucket = self.loc[self.owner[j]]
            m, w = self.duels[bucket]
            marker = ((1 << self.g)-1) << (self.offset+self.g*bucket)
            self.events[j, 0] = mask | m | marker, word | w
            self.events[j, 1] = mask | m | marker, word | w | marker

    def charge(self, determined):
        if determined < 0:
            raise ValueError("negative coordinate set")
        rows = set(self.raw.charge(determined & ((1 << self.raw.dim)-1)))
        for bit in bits((determined >> self.raw.dim) & ((1 << (self.z-self.raw.dim))-1)):
            if bit < len(self.pairs):
                for i in self.pairs[bit]:
                    rows.update(self.bundles[i])
            else:
                rows.update(self.bundles[(bit-len(self.pairs))//self.g])
        return frozenset(rows)

    def bounds(self, k):
        p, b, w = self.raw.p, self.raw.b, self.raw.width
        depth = k+p*b+p+self.groups*(self.f+self.g+self.a*(b+w))+1
        leaves = (1 << (1+k+p*b+p))*(
            (1+self.f)*(1+self.g)**2*(1 << (self.a*b))*(1+w)**self.a)**self.groups
        return depth, leaves

    def predict(self, selection, ask):
        """A path in the realizing tree. All questions are raw bit indices."""
        if self.raw.cover.missed(selection) or not set(selection) <= set(range(self.raw.cover.rows)):
            raise ValueError("not a cover")

        def eliminate(nodes, width, index):
            keep = {}
            for node in sorted(set(nodes)):
                q = node//width
                if q not in keep or ask(index[keep[q], node]):
                    keep[q] = node
            return list(keep.values())

        def read_name(r):
            return sum(ask(self.raw.b*r+i) << i for i in range(self.raw.b))

        def passes(term):
            mask, word = term
            return all(ask(i) == ((word >> i) & 1) for i in bits(mask))

        keep = eliminate(selection, self.raw.cluster, self.raw.index)
        names = set()
        for r in keep:
            j = read_name(r)
            if j < len(self.owner) and r in self.raw.cover.members[j]:
                names.add(j)
        groups = {self.loc[self.owner[j]] for j in names}
        live = eliminate(groups, self.f, self.comparison)
        active = set()
        for i in live:
            if not passes(self.duels[i]):
                continue
            start = self.offset + i*self.g
            sign = ask(start)
            if any(ask(start+k) != sign for k in range(1, self.g)):
                continue
            for r in self.bundles[i]:
                j = read_name(r)
                if j in names and r == self.owner[j] and passes(self.raw.terms[j]):
                    active.add((j, sign))
        return self.label(active, ask(self.z))

    def compile(self, selection):
        """Unroll reachable branches, suppressing repeated coordinate tests."""
        class Split(Exception):
            pass

        def build(mask, word):
            def ask(i):
                if i not in range(self.dim):
                    raise IndexError(i)
                if not mask & (1 << i):
                    raise Split(i)
                return (word >> i) & 1
            try:
                return self.predict(selection, ask)
            except Split as exc:
                i = exc.args[0]
                new = mask | (1 << i)
                return i, build(new, word), build(new, word | (1 << i))
        return build(0, 0)
