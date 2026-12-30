"""Check the private-edge construction and the leaf accounting for restarts."""
from collections import Counter
from itertools import islice

import pair_votes as pv
from trees import bits, demand, summary
from verify import functions, minimum
from verify_gates import direct_primes
from verify_pair_votes import emit


def independent(neighbors):
    fresh = sum(neighbors)
    result = 0
    while fresh:
        i = min(bits(fresh), key=lambda j: ((neighbors[j] & fresh).bit_count(), j))
        result |= i
        fresh &= ~(i | neighbors[i])
    return result


def private(rows, nset, degree, valid):
    verts = list(bits(nset))
    private_edges = {u: min(p for p in rows if p & nset == u) for u in verts}
    replace = {}
    graph = dict.fromkeys(verts, 0)
    for u in verts:
        others = {p ^ u for p in rows if p & u}
        replace[u] = sum({z & -z for z in others})
        demand(not (replace[u] & u), 'self replacement')
        for v in verts:
            if v != u and replace[u] & private_edges[v]:
                graph[u] |= v
                graph[v] |= u
    keep = independent(graph)
    demand((2*degree**2+1)*keep.bit_count() >= nset.bit_count(), 'independent')
    transversals = set()
    drop = keep
    while True:
        current = nset ^ drop
        for u in bits(drop):
            current |= replace[u]
        for j in bits(current):
            if all((current ^ j) & p for p in rows):
                current ^= j
        demand(current in valid and current & keep == keep ^ drop, 'trace after shrink')
        transversals.add(current)
        if not drop:
            break
        drop = (drop-1) & keep
    demand(len(transversals) == 1 << keep.bit_count(), 'noninjective traces')
    return len(transversals)


def census(n, start, stop):
    stats = Counter()
    for v in islice(functions(n), start, stop):
        table = tuple(v >> x & 1 for x in range(1 << n))
        pos = direct_primes(table, 1)
        rows = {p for p in pos if p.bit_count() >= 2}
        if not rows:
            stats['empty'] += 1
            continue
        degree = max(sum(bool(p & i) for p in rows) for i in bits(len(table)-1))
        unit = sum(pos-rows)
        neg = {q ^ unit for q in direct_primes(table, 0)}
        size = minimum(table)[0]
        demand(all(len(rows) <= degree*q.bit_count() for q in neg), 'covers')
        demand(1 << len(rows) <= size**(degree*(2*degree**2+1)), 'log bound')
        choices = sum(private(rows, q, degree, neg) for q in neg)
        stats.update(functions=1, transversals=len(neg), subset_checks=choices)
    emit(n=n, start=start, **stats)


def restart():
    # Reproduce the difference between an individual size and the aggregate.
    oracle = pv.Oracle(4, 7, lambda x: int(x & 3 == 3 or x & 12 == 12))
    attempts = []
    original = pv.terminal
    try:
        def record(*args):
            nonlocal completed
            label = original(*args)
            completed += 1
            return label

        pv.terminal = record
        while True:
            completed = 0
            try:
                out, risk = pv.attempt(oracle, 1, 4, Counter(), minimal=True)
            except pv.Refine:
                attempts.append(completed)
                continue
            demand(not risk and summary(out)[0] == completed, 'completed tree')
            attempts.append(completed)
            break
    finally:
        pv.terminal = original
    demand(attempts == [0, 3, 7] and sum(attempts) > 9, 'restart costs')
    emit(written_leaves=attempts, individual_bound=9, queries=oracle.queries)


if __name__ == '__main__':
    from argparse import ArgumentParser
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--dimension', type=int, choices=range(6))
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    opts = parser.parse_args()
    restart()
    for n in (range(6) if opts.dimension is None else (opts.dimension,)):
        census(n, opts.start, opts.stop)
