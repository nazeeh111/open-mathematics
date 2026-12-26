"""Checks of learning from partial certificates, using exact cube counts."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import islice
from json import dumps

from fractional import learn
from trees import bits, ceil_log, demand, leaves, predict
from verify import functions, minimum
from verify_gates import direct_primes


def check(n, table, size, epsilon, compress):
    seen = set()

    def ask(x):
        demand(0 <= x < len(table) and x not in seen, 'query')
        seen.add(x)
        return table[x]

    info = {}
    h = learn(n, size, epsilon, ask, compress=compress, stats=info)
    cap = info['cap']
    unresolved = 0
    mass = Fraction()
    for mask, word, b in leaves(h):
        lo = table[word]
        hi = table[word | ((1 << n)-1 ^ mask)]
        if lo != hi:
            demand(b == 0 and mask.bit_count() == cap, 'unresolved leaf')
            unresolved += 1
        else:
            demand(lo == b, 'wrong pure leaf')
        mass += Fraction(1, 1 << mask.bit_count())
    error = sum(predict(h, x) != y for x, y in enumerate(table))
    demand(mass == 1 and unresolved == info['unresolved'], 'mass')
    demand(error <= (1 << (n-cap))*unresolved <= epsilon*(1 << n), 'cutoff')
    if cap:
        fail = learn(n, size, epsilon, table.__getitem__, compress=compress, limit=cap-1)
        demand(fail is None, 'premature success')
    demand(info['queries'] == len(seen), 'membership accounting')
    for label, key in enumerate(('zeros', 'ones')):
        demand(info[key] <= len(direct_primes(table, label)), 'invented prime')
    demand(info['zeros'] + info['ones'] + cap + 1 == info['rounds'], 'attempt count')
    demand(info['visited'] <= info['rounds']*((2 << cap)-1), 'attempt budget')
    k = max(1, ceil_ratio(Fraction(info['max_ratio'])))
    limit = 1+2*k*ceil_log(size)
    demand(info['marks'] <= limit, 'mark bound')
    if epsilon:
        demand(cap <= 3*(limit+ceil_log(1/epsilon)), 'time bound')
    return info, error


def ceil_ratio(q):
    return -(-q.numerator // q.denominator)


def census(n, start, stop):
    counts = Counter(n=n)
    largest = Fraction(0)
    for j, v in enumerate(islice(functions(n), start, stop), start):
        table = tuple((v >> i) & 1 for i in range(1 << n))
        size, _ = minimum(table)
        for mode in (False, True):
            for eps in (Fraction(0), Fraction(1, 4)):
                try:
                    info, err = check(n, table, size, eps, mode)
                except Exception as exc:
                    raise RuntimeError(n, j, v, mode, eps) from exc
                counts.update(trials=1, inputs=len(table), errors=err, queries=info['queries'],
                              rounds=info['rounds'], leaves=info['leaves'], visited=info['visited'])
                largest = max(largest, Fraction(info['max_ratio']))
                counts['max_excess'] = max(counts['max_excess'], info['leaves']-size)
    print(dumps(dict(max_ratio=str(largest), **counts), sort_keys=True), flush=True)


def examples():
    # Monotone strict quadratic thresholds with negative coefficients and
    # explicit ties broken by an edge count or a penalty for pairs.
    for n in (6, 9, 12):
        edges = [(i, j) for i in range(n) for j in range(i+1, n)
                 if (3*i+7*j+i*j) % 11 < 5]
        masks = [(1 << i) | (1 << j) for i, j in edges]
        def polynomial(x):
            return 2*(n*x.bit_count()-sum(x & m == m for m in masks)
                      - n*(n//2)+len(edges)//4)+1
        table = tuple(int(polynomial(x) > 0) for x in range(1 << n))
        demand(min(table) < max(table), 'constant')
        demand(all(y <= table[x | i] for x, y in enumerate(table)
                   for i in bits(len(table)-1)), 'not monotone')
        size = minimum(table)[0] if n <= 9 else (1 << n)
        info, err = check(n, table, size, Fraction(1, 4), True)
        demand(Fraction(info['max_ratio']) <= 20, 'degree-two guarantee')
        print(dumps(dict(case='signed', n=n, edges=len(edges), size=size, errors=err, **info),
                    sort_keys=True), flush=True)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--examples', action='store_true')
    args = p.parse_args()
    if args.examples:
        examples()
    else:
        for n in (range(6) if args.dimension is None else (args.dimension,)):
            census(n, args.start, args.stop)
