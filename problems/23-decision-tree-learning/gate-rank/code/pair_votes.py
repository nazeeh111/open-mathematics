"""Learn an increasing Boolean target from directions of changing edges.

All sets of positions, including words, are integer masks. Only ask(word)
observes the target. The split criterion counts unordered collections of
pivotal pairs in distinct directions using the elementary symmetric sum.
"""
from collections import Counter
from fractions import Fraction

from incidence import shrink
from trees import bits, demand, summary, unfold


class Refine(Exception):
    """A terminal check found a pivotal pair absent from the frozen lists."""


class Oracle:
    """Always return a covering global prime, including on a cache hit."""

    def __init__(self, n, size, ask):
        self.full = (1 << n)-1
        self.size = size
        self.ask = ask
        self.rows = ([], [])
        self.queries = 0
        self.calls = 0

    def raw(self, word):
        self.queries += 1
        value = self.ask(word)
        demand(value in (0, 1), 'non-Boolean answer')
        return int(value)

    def cover(self, word):
        self.calls += 1
        for value, given in enumerate((word ^ self.full, word)):
            for row in self.rows[value]:
                if row & given == row:
                    return value, row
        b = self.raw(word)
        row = (shrink(word, self.raw) if b else
               shrink(self.full ^ word, lambda z: 1-self.raw(self.full ^ z)))
        demand(row not in self.rows[b] and sum(map(len, self.rows)) < self.size,
               'prime or leaf promise')
        self.rows[b].append(row)
        return b, row

    def frozen(self):
        return tuple(tuple(side) for side in self.rows)


def pairs(rows):
    """Records (direction, negative row, positive row), retaining duplicates."""
    return tuple((p & q, q, p) for q in rows[0] for p in rows[1]
                 if (p & q).bit_count() == 1)


def survive(records, bit, answer):
    """Each survivor keeps its original identity and global rows."""
    return tuple(record for record in records if not record[2-answer] & bit)


def counts(records):
    return Counter(row[0] for row in records)


def elementary(c, order):
    """Coefficient of z**order in product_i (1 + c[i] z)."""
    if len(c) < order:
        return 0
    values = [1] + [0] * order
    for j, multiplicity in enumerate(c.values(), 1):
        for h in range(min(j, order), 0, -1):
            values[h] += multiplicity * values[h-1]
    return values[order]


def split(records, free, order):
    """Minimize child potential, breaking ties by bit, then answer."""
    return min((elementary(counts(survive(records, i, b)), order), i, b)
               for i in bits(free) for b in (0, 1))


def prime_records(records, lo, hi, oracle):
    """Keep only current primes. Deleted occurrences stay out of this subtree."""
    free = lo ^ hi
    ok = ({}, {})
    for b in (0, 1):
        for record in records:
            row = record[1+b] & free
            if row not in ok[b]:
                ok[b][row] = all(oracle.cover((lo if b else hi) ^ row ^ i)[0] != b
                                 for i in bits(row))
    return tuple(r for r in records if ok[0][r[1] & free] and ok[1][r[2] & free])


def lift(word, label, path, free, oracle):
    """Produce a global prime whose projection is prime at every ancestor."""
    favorable = word if label else word ^ oracle.full
    opposite = 0 if label else oracle.full
    for i in (*bits(favorable & free), *reversed(path)):
        if favorable & i and oracle.cover(opposite ^ favorable ^ i)[0] == label:
            favorable ^= i
    # At the extreme of a global prime, it is the only possible cover.
    demand(oracle.cover(opposite ^ favorable) == (label, favorable), 'lifted prime')
    return favorable


def terminal(lo, hi, oracle, known, path):
    """Check both corners or certify a previously absent direction."""
    a, negative = oracle.cover(lo)
    if a:
        return 1
    b, positive = oracle.cover(hi)
    if not b:
        return 0
    word = lo
    for i in bits(lo ^ hi):
        word |= i
        label, row = oracle.cover(word)
        if label:
            if path is not None:
                negative = lift(word ^ i, 0, path, lo ^ hi, oracle)
                row = lift(word, 1, path, lo ^ hi, oracle)
            demand(negative & row == i, 'wrong pivotal direction')
            demand(negative not in known[0] or row not in known[1],
                   'edge available before terminal block')
            raise Refine
        negative = row
    raise ValueError('inconsistent corner labels')


def attempt(oracle, order, height, report, *, minimal=False):
    """Cut only in the first phase. Complete every terminal block in full."""
    known = oracle.frozen()
    unresolved = 0

    def step(state):
        nonlocal unresolved
        lo, hi, active, left, block, path = state
        report['nodes'] += 1
        def follow(i):
            return None if path is None else path+(i,)

        if block is None:
            if minimal:
                current = prime_records(active, lo, hi, oracle)
                report['removed'] += len(active)-len(current)
                active = current
            c = counts(active)
            if len(c) < order:
                block = sum(c)  # distinct singleton masks
                report['blocks'] += 1
            elif not left:
                unresolved += 1
                return 0
            else:
                _, i, _ = split(active, lo ^ hi, order)
                return (i, (lo, hi ^ i, survive(active, i, 0), left-1, None, follow(i)),
                        (lo | i, hi, survive(active, i, 1), left-1, None, follow(i)))
        if not block:
            return terminal(lo, hi, oracle, known, path)
        i = block & -block
        demand(i & (lo ^ hi), 'nonfresh terminal bit')
        return (i, (lo, hi ^ i, (), left, block ^ i, follow(i)),
                (lo | i, hi, (), left, block ^ i, follow(i)))

    tree = unfold((0, oracle.full, pairs(known), height, None, () if minimal else None), step)
    return tree, Fraction(unresolved, 1 << height)


def learn(n, size, epsilon, ask, *, stats=None, limit=None, minimal=False):
    """Increase total depth, trying all ways to divide it between the phases.

    With minimal=True, discard rows that lose minimality in a restriction.
    No threshold tests, hidden coordinates, certificates or promise parameters
    are supplied. A limit is optional for bounded experiments. None as output
    signals that the limit ran out. Zero tolerance requests an exact tree,
    outside the positive-tolerance time bound.
    """
    demand(n >= 0 and size >= 1 and 0 <= epsilon < 1
           and (limit is None or limit >= 0), 'problem parameters')
    eps = Fraction(epsilon)
    oracle = Oracle(n, size, ask)
    report = Counter()
    for depth in range(1+(n if limit is None else min(n, limit))):
        for order in range(1, depth+2):
            height = depth+1-order
            while True:
                report['attempts'] += 1
                try:
                    tree, risk = attempt(oracle, order, height, report, minimal=minimal)
                except Refine:
                    report['restarts'] += 1
                    continue
                break
            if risk <= eps:
                if stats is not None:
                    stats.update(report)
                    stats.update(queries=oracle.queries, calls=oracle.calls,
                                 zeros=len(oracle.rows[0]), ones=len(oracle.rows[1]),
                                 cap=depth, height=height, order=order, risk=str(risk),
                                 restarts=report['restarts'])
                    stats['leaves'], stats['depth'] = summary(tree)
                return tree
    return None
