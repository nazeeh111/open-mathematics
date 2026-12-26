"""Adaptive splitting from unfinished lists of minimal positive and negative terms.

Inputs are singleton-mask bit vectors as in trees.py. The first list stores
sets of zeros forcing zero, the second sets of ones forcing one. No threshold
polynomial, certificate lists or bound on fractional sensitivity is given.
"""
from collections import Counter
from fractions import Fraction
from functools import cache

from incidence import minimal, shrink
from trees import bits, demand, summary, unfold


def choose(rows):
    """Maximize frequency on either side, breaking ties by side, then bit."""
    best = None
    for b, side in enumerate(rows):
        count = Counter(i for term in side for i in bits(term))
        freq = max(count.values())
        i = min(bit for bit, value in count.items() if value == freq)
        proposal = (Fraction(len(side), freq), b, i)
        if best is None or proposal < best:
            best = proposal
    return best  # reciprocal frequency, desired answer, singleton mask


def child(rows, i, value, compress):
    """Keep lists separate. A surviving term may have lost its minimality under f."""
    out = []
    for b, side in enumerate(rows):
        if value == b:
            terms = tuple(term & ~i for term in side)
            out.append(minimal(terms) if compress else terms)
        else:
            out.append(tuple(term for term in side if not term & i))
    return tuple(out)


class Missing(Exception):
    """A desired sign and a compatible input of that sign."""


def write(n, known, ask, depth, compress, report):
    """Abort at the first empty list at a nonconstant node above the cap."""
    full = (1 << n)-1
    frontier = 0

    def step(state):
        nonlocal frontier
        lo, hi, rows, left, marks = state
        report['visited'] += 1
        report['marks'] = max(marks, report['marks'])
        if ask(lo):
            return 1
        if not ask(hi):
            return 0
        if not left:
            frontier += 1
            return 0
        for b, word in enumerate((lo, hi)):
            if not rows[b]:
                raise Missing(b, word)
        recip, preferred, i = choose(rows)
        report['max_ratio'] = max(report['max_ratio'], recip)
        demand(i & (lo ^ hi) == i, 'nonfresh split')
        return (i, (lo, hi ^ i, child(rows, i, 0, compress), left-1, marks+preferred),
                (lo | i, hi, child(rows, i, 1, compress), left-1, marks+1-preferred))

    rows = tuple(tuple(side) for side in known)
    tree = unfold((0, full, rows, depth, 0), step)
    return tree, frontier


def learn(n, size, epsilon, ask, *, limit=None, compress=True, stats=None):
    """Increase depth until the exact mass of the nonconstant frontier is small.

    Optional limit bounds depth, including aborted attempts. None as output
    means the trial has run out of depth. Zero error may be requested with
    epsilon=0, in which case the approximate running time bound does not apply.
    """
    demand(n >= 0 and size >= 1 and 0 <= epsilon < 1
           and (limit is None or limit >= 0), 'problem parameters')
    eps = Fraction(epsilon)
    full = (1 << n)-1
    query = cache(ask)
    known = ([], [])
    report = Counter()
    result = None
    for depth in range(1+(n if limit is None else min(limit, n))):
        while True:
            report['rounds'] += 1
            try:
                tree, frontier = write(n, known, query, depth, compress, report)
            except Missing as error:
                b, x = error.args
                p = shrink(x, query) if b else shrink(full ^ x, lambda y: 1-query(full ^ y))
                demand(p not in known[b] and sum(map(len, known)) < size, 'prime or leaf promise')
                known[b].append(p)
                continue
            break
        if frontier <= eps * (1 << depth):
            result = tree
            break
    if stats is not None:
        stats.update(report)
        stats.update(zeros=len(known[0]), ones=len(known[1]), marks=report['marks'],
                     max_ratio=str(report['max_ratio']), queries=query.cache_info().misses,
                     cap=depth, unresolved=frontier)
        if result is not None:
            stats['leaves'], stats['depth'] = summary(result)
    return result
