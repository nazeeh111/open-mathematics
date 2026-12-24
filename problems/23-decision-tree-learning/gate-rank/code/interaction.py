"""Exact planning on sets of bounded independence number.

The graph is recovered from membership queries. The history version admits
only the actual probes. The residual version can replace earlier tests by a
different assignment giving the identical function on the full cube.
"""
from functools import cache

from shadow import fit, recover, restrict, scope
from trees import bits, demand, summary, unfold


def adjacency(n, p):
    """Return bit neighborhoods in the interaction graph, including isolates."""
    neighbors = {1 << i: 0 for i in range(n)}
    for u, _ in p:
        for i in bits(u):
            neighbors[i] |= u ^ i
    return neighbors


def enumerate_sets(neighbors, cap):
    demand(cap >= 1, 'positive cap expected')
    full = sum(neighbors)

    @cache
    def alpha(mask):
        if mask == 0:
            return 0
        i = mask & -mask
        rest = mask ^ i
        return max(alpha(rest), 1+alpha(rest & ~neighbors[i]))

    # The first frontier with alpha above cap needs no extensions.
    queue = [0]
    for u in queue:
        for i in bits(full & ~((1 << u.bit_length())-1)):
            if alpha(u | i) <= cap:
                queue.append(u | i)
    return frozenset(queue)


def actual(p, size, family):
    plans = {}

    @cache
    def price(g, read):
        if not scope(g):
            return 1
        cost = size+1
        for i in bits(scope(g)):
            track = read | i
            if track not in family:
                continue
            low = restrict(g, i, 0)
            high = restrict(g, i, i)
            offer = price(low, track) + price(high, track)
            if offer < cost:
                cost = offer
                plans[g, read] = (i, (low, track), (high, track))
        return cost

    optimum = price(p, 0)
    if optimum > size:
        return None

    def step(state):
        g, _ = state
        if not scope(g):
            return int(bool(g))
        return plans[state]
    tree = unfold((p, 0), step)
    demand(summary(tree)[0] == optimum, 'wrong leaf count')
    return tree


def learn(n, size, ask, *, replace=True, limit=None, stats=None):
    """Find the first feasible cap. An optional limit bounds the search."""
    demand(n >= 0 and size >= 1 and (limit is None or limit >= 1), 'parameters')
    p, _ = recover(n, ask, stats=stats)
    graph = adjacency(n, p)
    end = max(n, 1) if limit is None else min(max(n, 1), limit)
    for cap in range(1, end+1):
        family = enumerate_sets(graph, cap)
        tree = (fit(p, family, size=size) if replace else actual(p, size, family))
        if stats is not None:
            stats.update(cap=cap, admitted=len(family))
        if tree is not None:
            return tree
    return None
