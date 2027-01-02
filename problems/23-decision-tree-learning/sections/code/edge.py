"""Expose complete gates even when the useful inputs are very rare.

The only functional input is an increasing membership oracle. All code
uses one-bit masks for tests, just as in groups.py.
"""

from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import combinations

from groups import Certificates, Result, bits, cube, discrepancy_words, expand, tiny


def witnesses(label, free, depth):
    """One arbitrary changing edge per relevant coordinate."""
    result = {}
    for v in bits(free):
        for x in discrepancy_words(free ^ v, tiny(2*depth + 1)):
            if label(x) != label(x | v):
                result[v] = x
                break
    return result


def propose(label, v, x, i, high):
    y = x | i if high else x & ~i
    return y if x != y and label(y) != label(y | v) else x


def walk(label, v, start, flags, high):
    """Keep an edge while trying a common update at each marked position."""
    x = start
    for i in bits(flags & ~v):
        x = propose(label, v, x, i, high & i)
    return x


def trial_faces(label, full, v, start, payments):
    """Group all histories that expose the same pinned face."""
    rest = full ^ v
    counts = Counter()
    n = full.bit_length()
    if 3*full.bit_count() <= 2*(payments + 1):
        # The discrepancy routine uses every word once in this case.
        # At a position, three choices keep its value and one tries a flip.
        reached = Counter({start: 1})
        for i in bits(rest):
            more = Counter()
            for x, mult in reached.items():
                more[x] += 3*mult
                more[propose(label, v, x, i, not (x & i))] += mult
            reached = more
        for x, mult in reached.items():
            for mask in cube(rest):
                counts[x & mask, full ^ mask] += mult
    else:
        triple = full | (full << n) | (full << (2*n))
        for word in discrepancy_words(triple, tiny(payments+1)):
            x = walk(label, v, start, word & full, (word >> n) & full)
            mask = (word >> (2*n)) & rest
            counts[x & mask, full ^ mask] += 1
    return counts


def least_module(label, free, seed, width, depth):
    """Least module containing the seed, or zero if it exceeds the width.

    All names of the seed must be relevant. A missing restriction is
    witnessed by two unequal nonconstant tables. In a dense test it
    suffices to compare tables within each common outside fiber.
    """
    c = seed
    n = free.bit_length()
    while c and c.bit_count() <= width:
        outside = free ^ c
        if free.bit_count() <= 6*depth + 1:
            rows = {x: tuple(label(x | y) for y in cube(c))
                    for x in cube(outside) if label(x) != label(x | c)}

            def differs(mask):
                first = {}
                for x, row in rows.items():
                    if first.setdefault(x & ~mask, row) != row:
                        return True
                return False
        else:
            def differs(mask):
                for word in discrepancy_words(outside | (mask << n), tiny(6*depth+1)):
                    x = word & outside
                    y = (x & ~mask) | ((word >> n) & mask)
                    if (label(x) != label(x | c) and label(y) != label(y | c)
                            and any(label(x | a) != label(y | a) for a in cube(c))):
                        return True
                return False
        if not differs(outside):
            return c
        lo, hi = 0, outside.bit_count()
        names = tuple(bits(outside))
        while hi - lo > 1:
            mid = (lo + hi)//2
            if differs(sum(names[:mid])):
                hi = mid
            else:
                lo = mid
        c |= names[lo]
    return 0


def discover(label, free, depth, width, degree, seeds):
    """A candidate pool made once at the root, independent of the fit."""
    edges = witnesses(label, free, depth)
    full = sum(edges)
    payments = 3*(degree + 1)*width

    @cache
    def find(ones, available):
        def local(x):
            return label(x | ones)
        relevant = tuple(witnesses(local, available, depth))
        found = set()
        for size in range(1, min(width, seeds, len(relevant))+1):
            for choice in combinations(relevant, size):
                group = least_module(local, available, sum(choice), width, depth)
                if group:
                    found.add(group)
        return frozenset(found)

    groups = set()
    for v, start in edges.items():
        counts = trial_faces(label, full, v, start & full, payments)
        hits = Counter()
        for (ones, available), weight in counts.items():
            for g in find(ones, available):
                if g & v:
                    hits[g] += weight
        total = sum(counts.values())
        groups.update(g for g, hit in hits.items() if hit << (payments+1) >= total)
    return frozenset(groups)


def fit(label, free, groups, steps):
    masks = {0}
    for _ in range(steps):
        more = {a | g for a in masks for g in groups}
        if more <= masks:
            break
        masks.update(more)
    pins = {p for a in masks for p in cube(a)}
    best = {}
    for p in sorted(pins, reverse=True):
        rest = free ^ p
        for x in cube(p):
            if label(x) == label(x | rest):
                best[x, rest] = (0, 1, 0, -label(x))
                continue
            moves = []
            for i in bits(rest):
                low = best.get((x, rest ^ i))
                high = best.get((x | i, rest ^ i))
                if low and high:
                    moves.append((0, low[1]+high[1], 1+max(low[2], high[2]), i))
            if moves:
                best[x, rest] = min(moves)
    if (0, free) not in best:
        raise ValueError("no exact tree found with these parameters")
    _, leaves, depth, _ = best[0, free]
    return expand(best, free), depth, leaves, sum(1 << p.bit_count() for p in pins)


def learn_exact(n, s, oracle, *, width, rank, degree, seeds):
    for a, minimum in ((n, 0), (s, 1), (width, 1), (rank, 2), (degree, 0), (seeds, 1)):
        if type(a) is not int or a < minimum:
            raise ValueError("invalid integer parameter")
    answers = Certificates(n, oracle)
    full = answers.full
    label = cache(answers)
    if label(0) == label(full):
        return Result(label(0), answers.queries, tuple(answers.rows),
                      Fraction(0), 1, 0, 1, 0), frozenset()
    q = min(n, (s.bit_length()-1) // (rank-1))
    if q == 0 or rank > width:
        raise ValueError("nonconstant target contradicts these bounds")
    width = min(width, n)
    depth = min(n, width*q)
    groups = discover(label, full, depth, width, min(n-1, degree), seeds)
    tree, height, leaves, faces = fit(label, full, groups, q)
    return Result(tree, answers.queries, tuple(answers.rows), Fraction(0),
                  leaves, height, faces, 1), groups
