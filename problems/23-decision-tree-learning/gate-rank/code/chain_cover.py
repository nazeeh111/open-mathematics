"""A cover of signed certificate rows by sequences with nested cores.

Weights are powers of two. For each certificate at most one bit can lie
outside its core. A row can occur in many paths of the cover.
"""
from collections import Counter

from sandwich import quotient, union
from trees import bits, ceil_log, demand


def best_path(rows, hits):
    """Maximize sum of 2^(-hits[row]) along a chain of one-bit deletions."""
    before = {}
    shift = max(hits.values(), default=0)
    for p in rows:
        weight = 1 << (shift-hits[p])
        # Core equality is allowed only at a strictly later row.
        block = {}
        for drop in (0, *bits(p)):
            core = p ^ drop
            score, prev = max((v for c, v in before.items() if not c & ~core),
                              key=lambda v: v[0], default=(0, None))
            block[core] = (score+weight, ((p, core), prev))
        for core, value in block.items():
            if core not in before or value[0] > before[core][0]:
                before[core] = value
    path = []
    _, end = max(before.values(), key=lambda v: v[0])
    while end is not None:
        cell, end = end
        path.append(cell)
    return tuple(reversed(path))


def cover(family):
    """Every row occurs on at least redundancy paths."""
    rows = sorted(set(family), key=lambda p: (p.bit_count(), p))
    demand(rows and all(rows), 'empty cover instance')
    if len(rows) == 1:
        p, = rows
        return 1, (((p, p),),)
    hits = Counter()
    redundancy = ceil_log(2*len(rows))
    paths = []
    # If repeated, deterministic choices will be identical. Batch a
    # path covering all rows, the only case where scores all scale equally.
    while min(hits[p] for p in rows) < redundancy:
        path = best_path(rows, hits)
        repeat = redundancy if len(path) == len(rows) else 1
        paths.extend([path]*repeat)
        for p, _ in path:
            hits[p] += repeat
    return redundancy, tuple(paths)


def lift(pair, blocks, inners, b):
    """Lift to fixed widest child rows before forming cores.

    Return the covering chains on outer positions. The second entry in
    each cell records positions having a raw representative in the core.
    """
    outer = quotient(pair, blocks)[b]
    wide = {m & -m: max(inners[m][b], key=lambda p: (p.bit_count(), p)) for m in blocks}
    raw = {union(wide[i] for i in bits(u)): u for u in outer}
    demand(len(raw) == len(outer) and raw.keys() <= set(pair[b]), 'missing product rows')
    redundancy, paths = cover(raw)
    out = []
    for path in paths:
        chain = []
        for p, core in path:
            u = raw[p]
            shared = sum(i for i in bits(u) if wide[i] & core)
            private = u ^ shared
            demand(not private or wide[private].bit_count() == 1, 'large private slot')
            chain.append((u, shared))
        out.append(tuple(chain))
    return redundancy, tuple(out)


def frequencies(covering, fixed, adverse, prices):
    """Weight each first surviving row by its chain's remaining price.

    The low bit of the exponent is a one-unit allowance for a private
    position. Once this allowance is absent it cannot reappear. If the
    first row is lost without its private position, all later rows die.
    """
    total = 0
    core, private = Counter(), Counter()
    _, paths = covering
    for chain in paths:
        for p, shared in chain:
            if p & adverse:
                continue
            exceptional = p & ~fixed & ~shared
            last_core = chain[-1][1]
            cost = sum(prices[i] for i in bits(last_core & ~fixed))
            weight = 1 << (cost + bool(exceptional))
            total += weight
            for i in bits(shared & ~fixed):
                core[i] += weight
            if exceptional:
                private[exceptional] += weight
            break
    return total, core, private
