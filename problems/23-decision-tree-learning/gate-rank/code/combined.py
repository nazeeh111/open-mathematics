"""Resolve conflicts only when they lie outside all low-class modules.

An unsuccessful formula build yields two raw indices. The temporary
assignment used to find them must never be installed in the output tree.
"""
from functools import cache

import pairs
from compiler import depth_bound
from learner import ClassPlan, identify
from trees import Node, demand


def trial(n, size, epsilon, ask, h, budget=None, *, trace=None, stats=None):
    """Try class limit h and an optional budget of conflicts on each path."""
    d = depth_bound(n, size, epsilon)
    demand(h >= 1, 'invalid class budget')
    h = min(h, max(1, n))
    full = (1 << n)-1
    pending = [(full, 0, 0)]
    done = []
    while pending:
        record = pending.pop()
        if isinstance(record, Node):
            record.high = done.pop()
            record.low = done.pop()
            done.append(record)
            continue
        free, ones, charged = record

        def current(x):
            return ask(ones | (x & free))

        if stats is not None:
            stats['calls'] = stats.get('calls', 0) + 1
            stats['max_pairs'] = max(stats.get('max_pairs', 0), charged)

        failed = []
        root = identify(n, size, current, min_classes=h, max_classes=h,
                        on_failure=lambda live, fixed: failed.append((live, fixed)))
        if root is not None:
            program = ClassPlan(root, n, min(d, free.bit_count()))
            done.append(program.write())
            if stats is not None:
                stats['regions'] = stats.get('regions', 0) + 1
                stats['states'] = stats.get('states', 0) + len(program.cache)
            continue
        if budget is not None and charged == budget:
            return None
        (live, fixed), = failed
        demand(not live & ~free and not live & fixed, 'invalid live restriction')
        edge = pairs.classify(live, fixed, size, current)
        demand(isinstance(edge, pairs.Conflict), 'failed build without a conflict')
        i, j = edge.i, edge.j
        demand(i != j and i & live and j & live, 'invalid conflict endpoints')
        if trace is not None:
            trace(free, ones, live, fixed, edge)

        # LIFO expansion in the order 00, 01, 10, 11. Only i and j have
        # been queried here. Both branches write separate copies of j.
        rest = free ^ i ^ j
        pending.append(Node(i, None, None))
        for a in (i, 0):
            pending.append(Node(j, None, None))
            for b in (j, 0):
                pending.append((rest, ones | a | b, charged+1))
    demand(len(done) == 1, 'invalid construction stack')
    return done[0]


def learn(n, size, epsilon, ask, *, stats=None):
    """Automatically balance the number of classes and the number of pairs."""
    demand(n >= 0 and size >= 1 and 0 < epsilon < 1, 'invalid parameters')
    oracle = cache(ask)
    attempts = 0
    for total in range(max(1, n)):
        for h in range(1, total+2):
            budget = total+1-h
            report = {} if stats is not None else None
            attempts += 1
            tree = trial(n, size, epsilon, oracle, h, budget, stats=report)
            if tree is not None:
                if stats is not None:
                    stats.update(report, h=h, budget=budget, trials=attempts,
                                 queries=oracle.cache_info().misses)
                return tree
    raise ValueError('no successful trial under the target promise')
