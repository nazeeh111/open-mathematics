"""Independently minimize the maximum number of interchangeability classes.

No prime lists or closure procedures are used in this dynamic program. Each
split contracts a whole module, recognized by inspecting every outside word.
"""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations
from json import dumps, loads
from pathlib import Path

from trees import bits, demand
from verify import functions


@cache
def subsets(mask):
    return tuple(i for i in range(1 << mask.bit_length()) if not i & ~mask)


@cache
def optimum(t):
    n = (len(t)-1).bit_length()
    if n < 2:
        return 1
    full = (1 << n)-1
    flags = tuple(bits(full))
    for i in flags:
        if all(y == t[x ^ i] for x, y in enumerate(t)):
            return optimum(tuple(t[x] for x in subsets(full ^ i)))
    # Use one gate, computing all transpositions directly from the table.
    reps = []
    for i in flags:
        if not any(all(t[x | i] == t[x | j] for x in subsets(full ^ i ^ j)) for j in reps):
            reps.append(i)
    best = len(reps)
    # In any other reduced representation a bottom gate is a proper module.
    for k in range(2, n):
        for choices in combinations(flags, k):
            g = sum(choices)
            inside = subsets(g)
            anchor, outer = None, []
            for y in subsets(full ^ g):
                lo, hi = t[y], t[y | g]
                outer.extend((lo, hi))
                if lo != hi:
                    a = tuple(t[y | v] for v in inside)
                    if anchor is not None and anchor != a:
                        break
                    anchor = a
            else:
                demand(anchor is not None, 'all entries were supposed essential')
                best = min(best, max(optimum(anchor), optimum(tuple(outer))))
    return best


def sweep(n):
    order = Counter()
    for v in functions(n):
        t = tuple(v >> x & 1 for x in range(1 << n))
        order['classes_'+str(optimum(t))] += 1
    # A verified recovered formula cannot use a smaller budget than optimum.
    # Equality of the histograms checks tightness over this entire dimension.
    log = Path(__file__).with_name('evidence') / 'classes.jsonl'
    report = loads(log.read_text().splitlines()[n])
    demand(order == {k: v for k, v in report.items() if k.startswith('classes_')},
           'parameter agreement')
    print(dumps(dict(n=n, optimum=order), sort_keys=True), flush=True)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    args = p.parse_args()
    for d in range(6) if args.dimension is None else [args.dimension]:
        sweep(d)
