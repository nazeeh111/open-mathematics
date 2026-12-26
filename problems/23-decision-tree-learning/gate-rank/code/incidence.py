"""Learn from incomplete lists of positive prime supports.

One side of the incidence graph consists of terms and the other of
variables. Removing a variable means querying its value. A removed
term is tested as a conjunction with a common cutoff for all such terms.
All other probes are chosen to make negative leaves minimal in the
current list. A failed leaf check produces a new global prime.
"""
from collections import Counter
from fractions import Fraction
from functools import cache

from trees import bits, ceil_log, demand, summary, unfold


def minimal(masks):
    out = []
    for a in sorted(set(masks), key=lambda u: (u.bit_count(), u)):
        if not any(b & a == b for b in out):
            out.append(a)
    return tuple(out)


def project(rows, zero, one):
    return minimal(u & ~one for u in rows if not u & zero)


def shrink(word, ask):
    """One pass from a known positive input to a minimal positive."""
    for i in bits(word):
        if ask(word ^ i):
            word ^= i
    return word


def columns(rows):
    """Row neighborhoods indexed by singleton column masks."""
    out = Counter()
    for a, row in enumerate(rows):
        for i in bits(row):
            out[i] |= 1 << a
    return out


def leader(rows):
    # A column in P whose incident rows include every row meeting P.
    occ = columns(rows)
    for p in rows:
        i = max(bits(p), key=lambda x: occ[x].bit_count())
        if all(not occ[j] & ~occ[i] for j in bits(p)):
            return i
    return None


def chordal(rows):
    """Weakly simplicial row elimination for chordal bipartite graphs.

    Empty rows are isolated. Duplicates remain valid as separate vertices.
    """
    rows = list(rows)
    while rows:
        occ = columns(rows)
        for a, p in enumerate(rows):
            sets = sorted((occ[i] for i in bits(p)), key=int.bit_count)
            if all(not x & ~y for x, y in zip(sets, sets[1:])):
                rows.pop(a)
                break
        else:
            return False
    return True


def obstruction(rows):
    """A pattern of three row indices and at most four columns.

    The center p contains i,j. The other rows contain respectively
    i alone and j alone of this pair, and each has a bit outside p.
    No assumption that the rows form an antichain is needed.
    """
    occ = columns(rows)
    for a, p in enumerate(rows):
        external = sum(1 << b for b, q in enumerate(rows) if q & ~p)
        for i in bits(p):
            left = occ[i] & external
            if not left:
                continue
            for j in bits(p & (i-1)):
                right = occ[j] & external
                if left & ~right and right & ~left:
                    b = ((left & ~right) & -(left & ~right)).bit_length()-1
                    c = ((right & ~left) & -(right & ~left)).bit_length()-1
                    x, y = rows[b] & ~p, rows[c] & ~p
                    return (a, b, c), i | j | (x & -x) | (y & -y)
    return None


def decompose(known, *, exact=False, limit=None, only_columns=False, stats=None):
    """Find a deletion within the budget or certify failure for the pattern.

    Search by iterative deepening. Chordal bipartite graphs also cause
    immediate success. The general FPT deletion routine cited in the paper
    can replace this search. Here we use only the elementary bounded pattern.
    """
    ordered = tuple(sorted(known))
    top = len(ordered) if not only_columns and not exact else sum(u.bit_count() for u in ordered)
    if limit is not None:
        top = min(top, limit)
    for bound in range(top+1):
        seen = set()
        stack = [(0, frozenset(), 0)]
        while stack:
            fixed, removed, cost = stack.pop()
            key = fixed, removed
            if key in seen:
                continue
            seen.add(key)
            if stats is not None:
                stats['trials'] += 1
            kept = tuple(u for u in ordered if u not in removed)
            rows = tuple(u & ~fixed for u in kept)
            bad = obstruction(rows)
            if bad is None or chordal(rows):
                if stats is not None:
                    stats['cost'] = max(stats['cost'], cost)
                    stats['columns'] = max(stats['columns'], fixed.bit_count())
                    stats['exceptions'] = max(stats['exceptions'], len(removed))
                    stats['chordal'] += int(bad is not None)
                return fixed, tuple(sorted(removed))
            if cost == bound:
                continue
            positions, mask = bad
            # Try exceptional rows first in the approximate version.
            options = [(fixed | i, removed, cost+1) for i in bits(mask)]
            if not only_columns:
                for a in positions:
                    u = kept[a]
                    fee = ceil_log(u.bit_count()+1) if exact else 1
                    if cost+fee <= bound:
                        options.append((fixed, removed | {u}, cost+fee))
            stack.extend(options if not exact else reversed(options))
    return None


class Miss(Exception):
    """An uncovered positive input, before shrinking."""


def write(n, known, ask, controls, exceptions, epsilon, report):
    full = (1 << n)-1
    limit = n if epsilon is None else min(n, 3*(len(exceptions)+ceil_log(1/epsilon)))
    rest = set(known).difference(exceptions)

    def step(state):
        zero, one, left, rows = state
        report['visited'] += 1
        if rows is None:
            todo = controls & ~(zero | one)
            if todo:
                i = todo & -todo
                return i, (zero | i, one, left, None), (zero, one | i, left, None)
            for p in exceptions:
                if p & zero:
                    continue
                live = p & ~one
                if not live:
                    return 1
                if not left:
                    report['cutoffs'] += 1
                    return 0
                i = live & -live
                return i, (zero | i, one, left-1, None), (zero, one | i, left-1, None)
            rows = project(rest, zero, one)
            report['cells'] += 1
        if not rows:
            word = full ^ zero
            if ask(word):
                raise Miss(word)
            report['verified'] += 1
            return 0
        if rows[0] == 0:
            return 1
        i = leader(rows)
        demand(i is not None and not i & (zero | one), 'missing fresh leader')
        return i, (zero | i, one, left, tuple(v for v in rows if not v & i)), (
            zero, one | i, left, project(rows, 0, i))
    return unfold((0, 0, limit, None), step)


def learn(n, size, epsilon, ask, *, limit=None, only_columns=False, dual=False, stats=None):
    """Use epsilon=None for an exact trial with length-weighted exceptions.

    An optional limit caps the deletion search. Failure at this limit returns
    None. With dual=True, work with the monotone function 1-f(1-x).
    """
    demand(n >= 0 and size >= 1 and (epsilon is None or 0 < epsilon < 1)
           and (limit is None or limit >= 0), 'problem parameters')
    eps = None if epsilon is None else Fraction(epsilon)
    full = (1 << n)-1
    query = cache((lambda x: 1-ask(full ^ x)) if dual else ask)
    known = set()
    out = Counter()
    result = None
    while True:
        out['rounds'] += 1
        chosen = decompose(known, exact=eps is None, limit=limit,
                           only_columns=only_columns, stats=out)
        if chosen is None:
            break
        try:
            tree = write(n, known, query, *chosen, eps, out)
        except Miss as error:
            p = shrink(error.args[0], query)
            demand(p not in known and len(known) < size, 'new prime or leaf promise')
            known.add(p)
            continue
        if dual:
            def flip(state):
                u, = state
                return 1-u if isinstance(u, int) else (u.bit, (u.high,), (u.low,))
            tree = unfold((tree,), flip)
        result = tree
        break
    if stats is not None:
        stats.update(out)
        stats.update(primes=len(known), queries=query.cache_info().misses)
        if result is not None:
            stats['leaves'], stats['depth'] = summary(result)
    return result
