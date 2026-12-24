"""Exact monotone membership learning with equivalent restrictions as states.

A monomial x^S uses the positive literals in S. A polynomial is the sorted tuple
of (S, nonzero integer coefficient). All restrictions are functions on the
original cube, independent of their pinned bits. No hidden tree is read.
"""
from collections import Counter
from functools import cache

from trees import bits, demand, summary, unfold


def subsets(mask):
    """Include both endpoints, in decreasing mask order."""
    x = mask
    while True:
        yield x
        if not x:
            return
        x = (x-1) & mask


def canonical(coeff):
    return tuple(sorted((m, c) for m, c in coeff.items() if c))


def evaluate(p, word):
    return sum(c for m, c in p if m & word == m)


def scope(p):
    answer = 0
    for m, _ in p:
        answer |= m
    return answer


def restrict(p, fixed, ones):
    """Canonical polynomial for the full-cube residual."""
    coeff = {}
    for m, c in p:
        if m & fixed & ~ones:
            continue
        key = m & ~fixed
        coeff[key] = coeff.get(key, 0)+c
    return canonical(coeff)


def coefficients(family, ask):
    """Subset inversion on a downward-closed family."""
    data = {u: int(ask(u)) for u in family}
    union = 0
    for u in family:
        union |= u
    for i in bits(union):
        for u in family:
            if u & i:
                data[u] -= data[u ^ i]
    return canonical(data)


def nonboolean(p):
    """A point with p(p-1) nonzero, if one exists on the cube."""
    out = {}
    for j, (u, c) in enumerate(p):
        out[u] = out.get(u, 0)+c*(c-1)
        for k in range(j):
            v, d = p[k]
            out[u | v] = out.get(u | v, 0)+2*c*d
    return min((u for u, c in out.items() if c), default=None)


def difference(p, family, full, ask):
    """Find a disagreement with a monotone target or certify equality."""
    z = nonboolean(p)
    if z is not None:
        return z, 'nonboolean'
    for i in bits(scope(p)):
        derivative = tuple((u ^ i, c) for u, c in p if u & i)
        z = nonboolean(derivative)
        if z is not None:
            # The candidate declines, hence one endpoint disagrees.
            return (z if ask(z) == 0 else z | i), 'decreasing'
    # The lower endpoints already match by interpolation. Positive and
    # negative prime supports of this Boolean monotone candidate are in family.
    for u in sorted(family):
        z = full ^ u
        if evaluate(p, z) != ask(z):
            return z, 'corner'
    return None, 'certified'


def extend(p, family, z, ask):
    """Find one new subset of an unknown nonzero monomial.

    At each call the mixed difference on active at exterior word z is
    nonzero. Its value at the all-zero exterior vanishes while active is
    in the interpolated family. Binary search needs no monotonicity.
    """
    active = 0

    def gap(x):
        val = 0
        for u in subsets(active):
            w = x | u
            delta = int(ask(w))-evaluate(p, w)
            val += -delta if (active ^ u).bit_count() & 1 else delta
        return val

    demand(gap(z) != 0, 'invalid counterexample')
    while active in family:
        lo, hi = 0, z
        while (hi ^ lo).bit_count() > 1:
            gap_bits = list(bits(hi ^ lo))
            mid = lo | sum(gap_bits[:len(gap_bits)//2])
            if gap(mid) == 0:
                lo = mid
            else:
                hi = mid
        demand((lo ^ hi).bit_count() == 1, 'missing changing edge')
        active |= lo ^ hi
        z = lo
    return active


def recover(n, ask, *, stats=None, limit=None):
    """Return the real multilinear expansion and its entire downward closure.

    Only f(0), f(1) and ordinary membership queries are required. The zero
    polynomial uses the family containing just the empty mask. With a
    limit the search returns None when this family must exceed the cap.
    """
    demand(n >= 0 and (limit is None or limit >= 1), 'invalid recovery parameters')
    full = (1 << n)-1
    query = cache(ask)
    family = {0}
    reasons = Counter()
    while True:
        p = coefficients(family, query)
        z, why = difference(p, family, full, query)
        if z is None:
            if stats is not None:
                stats.update(queries=query.cache_info().misses, masks=len(family),
                             coefficients=len(p), degree=max((u.bit_count() for u, _ in p),
                                                             default=0),
                             corrections=dict(reasons))
            return p, frozenset(family)
        reasons[why] += 1
        mask = extend(p, family, z, query)
        demand(mask not in family, 'no progress')
        # Every proper prefix used on this descent was in the downward
        # family. Even the new set has at most twice its old cardinality
        # in subsets, so a failed capped trial has bounded work.
        family.update(subsets(mask))
        if limit is not None and len(family) > limit:
            return None


def unions(family, count):
    demand(count >= 0, 'invalid union count')
    current = {0}
    for _ in range(count):
        nxt = current | {m | t for m in current for t in family}
        if nxt == current:
            break
        current = nxt
    return current


def fit(p, masks, *, size=None, stats=None):
    """Minimum exact leaves with an admitted representative at each internal node.

    Constant children are always legal. Distinct node occurrences may use
    the same function in the planning table. Expansion retains both copies.
    """
    if size is not None:
        demand(size >= 1, 'invalid budget')
    if not scope(p):
        return evaluate(p, 0)
    choices = {p, (), ((0, 1),)}
    for mask in masks:
        for ones in subsets(mask):
            choices.add(restrict(p, mask, ones))
    price = {(): 1, ((0, 1),): 1}
    plan = {}
    for g in sorted(choices, key=lambda h: (scope(h).bit_count(), h)):
        if not scope(g):
            continue
        for i in bits(scope(g)):
            u, v = restrict(g, i, 0), restrict(g, i, i)
            if u not in price or v not in price:
                continue
            cost = price[u]+price[v]
            if size is not None and cost > size:
                continue
            if g not in price or price[g] > cost:
                price[g] = cost
                plan[g] = (i, u, v)
    if stats is not None:
        stats.update(states=len(choices), feasible=len(price), cost=price.get(p))
    if p not in price:
        return None
    tree = unfold(p, lambda t: plan[t] if t in plan else evaluate(t, 0))
    demand(summary(tree)[0] == price[p], 'wrong expansion')
    return tree


def learn(n, size, ask, count=1, *, stats=None):
    """Exact learner under the monomial condition. Return None if it fails."""
    demand(count >= 1, 'positive union count expected')
    p, family = recover(n, ask, stats=stats)
    masks = unions(family, count)
    if stats is not None:
        stats['unions'] = len(masks)
    return fit(p, masks, size=size, stats=stats)
