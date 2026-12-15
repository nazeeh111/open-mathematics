"""Signed activations, exact expansions and a cover-to-tree compiler.

The monomial for S has key sum(2**i for i in S). Walsh keys use the
same supports, with chi_S(x) = (-1)**sum(x_i for i in S).
No operation requires a full truth table. The optional small widths
are for finite tests, not the asymptotic bounds.
"""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import prod

from pointers import bits

TRIPLES = ((0, 2, 3), (0, 1, 4), (0, 3, 4), (1, 2, 3), (1, 2, 4),
           (0, 1, 5), (0, 2, 5), (1, 3, 5), (2, 4, 5), (3, 4, 5))
TERMS = [(1, (i,)) for i in range(6)]
TERMS += [(-1, pair) for pair in combinations(range(6), 2)]
TERMS += [(1, triple) for triple in TRIPLES]


def gate(xs):
    if len(xs) != 6:
        raise ValueError("six arguments required")
    return sum(sign * prod(xs[i] for i in indices) for sign, indices in TERMS)


def compose(xs, operation, zero):
    if not xs:
        raise ValueError("empty cluster array")
    while len(xs) > 1:
        xs = xs + [zero] * (-len(xs) % 6)
        xs = [operation(xs[i:i+6]) for i in range(0, len(xs), 6)]
    return xs[0]


def submasks(mask):
    u = mask
    while True:
        yield u
        if u == 0:
            break
        u = (u-1) & mask


def linear(terms):
    result = defaultdict(int)
    for scale, poly in terms:
        for key, value in poly.items():
            result[key] += scale * value
    return {k: v for k, v in result.items() if v}


def multiply(a, b):
    result = defaultdict(int)
    for i, v in a.items():
        for j, w in b.items():
            result[i | j] += v*w
    return {k: v for k, v in result.items() if v}


def conjunction(mask, word):
    return {word | s: (-1)**s.bit_count() for s in submasks(mask ^ word)}


def gate_poly(xs):
    def products():
        for scale, indices in TERMS:
            p = xs[indices[0]]
            for i in indices[1:]:
                p = multiply(p, xs[i])
            yield scale, p
    return linear(products())


def walsh(poly):
    result = defaultdict(Fraction)
    for key, v in poly.items():
        coefficient = Fraction(v, 1 << key.bit_count())
        for s in submasks(key):
            result[s] += (-1)**s.bit_count() * coefficient
    return {k: v for k, v in result.items() if v}


class Signed:
    def __init__(self, oracle, guard=None):
        self.raw = oracle
        self.groups = oracle.p
        self.owner = tuple(map(min, oracle.cover.members))
        self.group = tuple(r // oracle.cluster for r in self.owner)
        self.g = oracle.width + 2*oracle.b if guard is None else guard
        if self.g < 1:
            raise ValueError("empty marker")
        self.z = oracle.dim + oracle.cover.rows * self.g
        self.dim = self.z+1
        self.toggle = (1 << self.dim) - (1 << oracle.dim)
        self.width = oracle.width + self.g
        self.events = {}
        for j, ((mask, word), r) in enumerate(zip(oracle.terms, self.owner)):
            tag = ((1 << self.g)-1) << (oracle.dim + self.g*r)
            self.events[j, 0] = mask | tag, word
            self.events[j, 1] = mask | tag, word | tag

    def label(self, active, tie):
        vectors = [[0]*self.groups for _ in range(2)]
        for j, sign in active:
            vectors[sign][self.group[j]] = 1
        neg, pos = [compose(v, gate, 0) for v in vectors]
        return tie if neg == pos else pos

    def activations(self, x):
        return {k for k, (m, w) in self.events.items() if x & m == w}

    def __call__(self, x):
        return self.label(self.activations(x), x >> self.z & 1)

    def charge(self, determined):
        if determined < 0:
            raise ValueError("negative coordinate set")
        rows = set(self.raw.charge(determined & ((1 << self.raw.dim)-1)))
        for i in bits(determined & ((1 << self.z)-1)):
            if i >= self.raw.dim:
                rows.add((i-self.raw.dim)//self.g)
        return frozenset(rows)

    def expansions(self):
        groups = [[{} for _ in range(self.groups)] for _ in range(2)]
        for (j, sign), (mask, word) in self.events.items():
            q = self.group[j]
            groups[sign][q] = linear(((1, groups[sign][q]), (1, conjunction(mask, word))))
        c, a = [compose(v, gate_poly, {}) for v in groups]
        both = multiply(a, c)
        tie = linear(((1, {0: 1}), (-1, a), (-1, c), (2, both)))
        real = linear(((1, a), (-1, both), (1, multiply({1 << self.z: 1}, tie))))
        binary = {s: 1 for s, v in real.items() if v % 2}
        return real, binary, walsh(real)

    def compile(self, selection):
        """First eliminate rows, then read names, then check distinct candidates.

        Reused tuples in memory stand for repeated subtrees. Unreachable
        branches can be arbitrary, and their leaves are counted too.
        """
        raw = self.raw
        selected = tuple(sorted(set(selection)))
        if (any(i not in range(raw.cover.rows) for i in selected)
                or raw.cover.missed(selected)):
            raise ValueError("not a cover")

        def verify(remaining, active):
            if not remaining:
                return self.z, self.label(active, 0), self.label(active, 1)
            k = remaining[0]
            failure = verify(remaining[1:], active)
            result = verify(remaining[1:], active | {k})
            mask, word = self.events[k]
            for i in bits(mask):
                result = ((i, failure, result) if word >> i & 1
                          else (i, result, failure))
            return result

        def names(rows, known, i=0, value=0):
            if not rows:
                return verify(tuple((j, a) for j in sorted(known) for a in (0, 1)), set())
            r = rows[0]
            if i == raw.b:
                if value < len(raw.terms) and r in raw.cover.members[value]:
                    known = known | {value}
                return names(rows[1:], known)
            return (r*raw.b+i, names(rows, known, i+1, value),
                    names(rows, known, i+1, value + (1 << i)))

        def duel(rows):
            for r, s in zip(rows, rows[1:]):
                if r // raw.cluster == s // raw.cluster:
                    return (raw.index[r, s], duel(tuple(i for i in rows if i != s)),
                            duel(tuple(i for i in rows if i != r)))
            return names(rows, set())
        return duel(selected)
