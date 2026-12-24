"""Exact obstruction and tree checks. Subranges use zero-based function indices."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations
from json import dumps
from math import comb
from random import Random

import local
from trees import bits, demand, leaves, summary
from verify import functions
from verify_optimum import subsets
from verify_gates import direct_primes


def witness(h, ones, live):
    return (not h(ones) and h(ones | live) and
            all(not h(ones | i) and h(ones | (live ^ i)) for i in bits(live)))


def obstructions(n, f):
    flags = tuple(1 << i for i in range(n))
    return [g for r in (3, 4) for group in combinations(flags, r) for g in [sum(group)]
            if any(witness(f, y, g) for y in subsets(((1 << n)-1) ^ g))]


def packing(edges):
    @cache
    def best(live):
        return max([0] + [1 + best(live ^ g) for g in edges if g & live == g])
    base = 0
    for g in edges:
        base |= g
    return best(base)


def run(n, f, out, small=True, special=None, prime_count=None):
    full = (1 << n)-1
    if small:
        table = tuple(f(x) for x in range(1 << n))
        prime_count = sum(len(direct_primes(table, b)) for b in (0, 1))
        possible = obstructions(n, f)
        nu = packing(possible)
    queries = 0

    def ask(x):
        nonlocal queries
        queries += 1
        demand(0 <= x <= full, 'query out of range')
        return int(f(x))

    def trace(free, ones, bad):
        demand(3 <= bad.free.bit_count() <= 4 and not bad.free & ~free, 'bad support')
        demand(bad.ones & ~free == ones and not bad.ones & bad.free, 'context drift')
        demand(witness(f, bad.ones, bad.free), 'not an obstruction')
        out[bad.reason] += 1
        if small:
            demand(bad.free in possible, 'missing direct obstruction')
        if special is not None:
            demand(bad.free & special, 'missed the controller set')

    t = local.learn(n, ask, trace=trace)
    size, depth = summary(t)
    mass = 0
    for fixed, ones, label in leaves(t):
        demand(f(ones) == f(ones | (full ^ fixed)) == label, 'corner error')
        mass += 1 << (n-fixed.bit_count())
    demand(mass == 1 << n, 'missing inputs')
    if small:
        demand(size <= prime_count * 16**nu, 'expanded bound')
        if not nu:
            out['no_obstruction'] += 1
            demand(size == prime_count, 'inexact prime budget')
    out.update(dict(trials=1, assignments=mass, queries=queries))
    out['max_leaves'] = max(out['max_leaves'], size)
    out['max_depth'] = max(out['max_depth'], depth)


def addresses(a):
    words = [x for x in range(1 << a) if x.bit_count() == a//2]
    L = len(words)//2
    n = a+L+1
    labels = {x: divmod(j, 2) for j, x in enumerate(words)}
    def ask(x):
        z = x & ((1 << a)-1)
        if z in labels:
            j, sign = labels[z]
            return int((x >> (a+j) & 3).bit_count() >= 2-sign)
        return int(z.bit_count() > a//2)
    out = Counter(n=n, controls=a, data=L+1)
    run(n, ask, out, False, (1 << a)-1)
    out['assignments'] = '2^'+str(n)
    print(dumps(dict(case='address_path', **out), sort_keys=True), flush=True)


def samples(n, trials):
    rng = Random(927315)
    out = Counter(n=n)
    for _ in range(trials):
        terms = rng.sample(range(1, 1 << n), rng.randrange(2, 2*n))
        def f(x):
            return int(any(x & t == t for t in terms))
        run(n, f, out, False)
    print(dumps(dict(case='random', **out), sort_keys=True), flush=True)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--extra', action='store_true')
    args = p.parse_args()
    if args.extra:
        for a in (4, 6):
            addresses(a)
        for n in (6, 7, 9):
            samples(n, 256)
    else:
        for n in (range(6) if args.dimension is None else [args.dimension]):
            out = Counter(n=n)
            for ix, v in enumerate(functions(n)):
                if ix < args.start:
                    continue
                if args.stop is not None and ix >= args.stop:
                    break
                try:
                    run(n, lambda x: v >> x & 1, out)
                except Exception as exc:
                    raise ValueError((n, ix, v)) from exc
            print(dumps(out, sort_keys=True), flush=True)
