"""Small exact transversal comparisons and the sharp grid example."""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
from json import dumps
from math import prod

from orbits import uncovered
from transversals import dual
from trees import bits, demand
from verify import functions


def sharp(m):
    # For both signs, every support consists of a class and one member
    # of its cyclic predecessor. Only strictly interior rows are uncovered.
    base = (1 << m)-1
    groups = [base << (m*j) for j in range(3)]
    terms = {g | i for j, g in enumerate(groups) for i in bits(groups[j-1])}
    demand(len(terms) == 3*m and all(a & b for a in terms for b in terms), 'opposite conflict')
    count = 0
    for v in product(range(m+1), repeat=3):
        x = sum(((1 << t)-1) << (m*j) for j, t in enumerate(v))
        gap = all(x & t not in (0, t) for t in terms)
        count += int(gap)
        demand(gap == all(0 < k < m for k in v), 'endpoint parity')
    y = uncovered(groups, terms, terms, m)
    demand(y is not None and all(y & t not in (0, t) for t in terms), 'missed hole')
    interior = prod(g.bit_count() for g in groups if y & g not in (0, g))
    demand(interior == m*m**2, 'sharp product')
    return dict(width=m, holes=count, product=interior)


def sweep(n, start, stop):
    full = (1 << n)-1
    out = Counter(n=n)
    for ix, table in enumerate(functions(n)):
        if ix < start:
            continue
        if stop is not None and ix >= stop:
            break
        def f(x):
            return table >> x & 1
        edges = {x for x in range(full+1) if f(x) and not any(f(x ^ i) for i in bits(x))}
        want = {full ^ x for x in range(full+1)
                if not f(x) and all(f(x | i) for i in bits(x ^ full))}
        st = {}
        got = dual(n, edges, st)
        demand(len(got) == len(want) and set(got) == want, f'clutter {n} index {ix}')
        out.update(dict(clutters=1, inputs=len(edges), outputs=len(want), trials=st['trials']))
        out['max_classes'] = max(out['max_classes'], st['classes'])
    return out


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    args = p.parse_args()
    print(dumps(dict(cycle=[sharp(m) for m in (2, 3, 5, 9, 20)]), sort_keys=True), flush=True)
    for n in range(6) if args.dimension is None else [args.dimension]:
        print(dumps(sweep(n, args.start, args.stop), sort_keys=True), flush=True)
