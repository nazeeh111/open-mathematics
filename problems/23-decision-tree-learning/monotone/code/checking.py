"""Checking tests for mixed read-once formulas, including high arity."""
from itertools import combinations, product
from functools import lru_cache
from syntax import bits, column, demand, essential, rows, stackorder


@lru_cache(maxsize=8192)
def local_views(size, k, table, active):
    """Attainable local tables on the active child outputs, with a pin mask."""
    p = active.bit_count()
    others = ((1 << size)-1) ^ active
    results = {}
    if k:
        idle = tuple(bits(others))
        for j in range(1, p+1):
            if 0 <= k-j <= len(idle):
                word = sum(1 << x for x in range(1 << p) if x.bit_count() >= j)
                results[word] = sum(idle[:k-j])
    else:
        for fix in rows(others):
            word = sum(((table >> (fix | free)) & 1) << j
                       for j, free in enumerate(rows(active)))
            if essential(word, p):
                results[word] = fix
    return tuple(results.items())


@lru_cache(maxsize=16384)
def substitute(word, masks, p):
    table = 0
    for j in range(1 << p):
        q = sum(((v >> j) & 1) << i for i, v in enumerate(masks))
        table |= ((word >> q) & 1) << j
    return table


def projections(root, u):
    """Compute one outside pin per full-support restriction to mask u."""
    p = u.bit_count()
    raw = {b: column(j, p) for j, b in enumerate(bits(u))}
    live = {}
    for v in stackorder(root):
        if not v.support & u:
            continue
        if not v.children:
            live[v] = {raw[v.support]: 0}
            continue
        active = sum(1 << j for j, g in enumerate(v.children) if g.support & u)
        opts = [live[g].items() for g in v.children if g.support & u]
        data = {}
        for word, setting in local_views(len(v.children), v.k, v.table, active):
            fixed = sum(g.support for i, g in enumerate(v.children) if setting >> i & 1)
            for group in product(*opts):
                masks, pins = zip(*group)
                key = substitute(word, masks, p)
                data.setdefault(key, fixed | sum(pins))
        live[v] = data
    return live[root]


def tests(root, d):
    demand(d >= 3)
    n = root.support.bit_count()
    bound = d
    # If the full face fits, it subsumes every smaller check.
    if n <= bound:
        return set(rows(root.support))
    suite = set()
    for size in range(1, bound+1):
        for coords in combinations(bits(root.support), size):
            u = sum(coords)
            for pin in projections(root, u).values():
                suite.update(pin | x for x in rows(u))
    return suite


def check_table(root, d):
    return [(x, root(x)) for x in sorted(tests(root, d))]
