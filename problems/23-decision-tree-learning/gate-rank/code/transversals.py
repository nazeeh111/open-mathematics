"""List the inclusion-minimal hitting sets of an explicitly supplied clutter.

All sets are integer masks on n bits. The complexity accounts for each input
edge and each output transversal separately, even for interchangeable bits.
"""
from orbits import minima, partition, recover
from trees import demand


def dual(n, edges, stats=None):
    edges = tuple(edges)
    demand(n >= 0 and all(isinstance(x, int) and 0 <= x < 1 << n for x in edges),
           'edge outside the vertex set')
    p = minima(edges)
    demand(len(p) == len(edges), 'expected an antichain without repetitions')
    groups = partition(n, (set(p),))
    def ask(x):
        return int(any(x & t == t for t in p))
    bound = max(1, len(p))
    trials = 0
    while True:
        trials += 1
        try:
            h = recover(n, bound, len(groups), ask, stats)
        except ValueError as e:
            if str(e) != 'section exceeds supplied leaf bound':
                raise
            bound *= 2
            continue
        demand(h is not None and set(h.pos) == set(p), 'dual recovery failed')
        if stats is not None:
            stats.update(classes=len(groups), bound=bound, trials=trials)
        return h.neg
