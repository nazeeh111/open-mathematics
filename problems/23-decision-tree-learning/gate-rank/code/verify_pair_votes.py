"""Exhaustive checks for the learner and elementary symmetric counts."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, islice, product
from json import dumps

import pair_votes as pv
from trees import bits, demand, leaves, predict
from verify import functions, minimum
from verify_gates import direct_primes


def emit(**values):
    print(dumps(values, sort_keys=True), flush=True)


def check(n, table, size, epsilon, earlier=False, *, minimal=False):
    calls = 0

    def ask(x):
        nonlocal calls
        demand(0 <= x < len(table), 'oracle domain')
        calls += 1
        return table[x]

    info = {}
    h = pv.learn(n, size, epsilon, ask, stats=info, minimal=minimal)
    depth = info['cap']
    order = info['order']
    bad = total = Fraction(0)
    for mask, word, b in leaves(h):
        mass = Fraction(1, 1 << mask.bit_count())
        total += mass
        demand(mask < len(table), 'nonexistent variable')
        a, z = table[word], table[word | ((len(table)-1) ^ mask)]
        if a != z:
            bad += mass
            demand(b == 0 and mask.bit_count() == info['height'], 'cutoff')
        else:
            demand(b == a, 'wrong pure leaf')
    errors = sum(predict(h, x) != y for x, y in enumerate(table))
    demand(total == 1 and bad == Fraction(info['risk']), 'leaf volumes')
    demand(Fraction(errors, len(table)) <= bad <= epsilon, 'guarantee')
    demand(info['queries'] == calls <= (n+1)*(info['zeros']+info['ones'])
           <= (n+1)*size, 'oracle budget')
    demand(info['restarts'] <= info['zeros']+info['ones'], 'progress')
    demand(info['attempts'] == info['restarts']+depth*(depth+1)//2+order, 'schedule')
    demand(info['depth'] <= depth <= n and info['leaves'] <= 1 << depth, 'output size')
    demand(info['nodes'] <= info['attempts']*((2 << depth)-1), 'all attempts')
    if earlier and depth:
        demand(pv.learn(n, size, epsilon, table.__getitem__, limit=depth-1, minimal=minimal) is None, 'cap')
    return info, errors


def census(n, start, stop):
    counts = Counter()
    example = best = None
    for j, v in enumerate(islice(functions(n), start, stop), start):
        table = tuple((v >> i) & 1 for i in range(1 << n))
        size, _ = minimum(table)
        for epsilon in (Fraction(0), Fraction(1, 4)):
            try:
                info, errors = check(n, table, size, epsilon, n <= 4)
            except Exception as exc:
                raise RuntimeError(n, j, v, epsilon) from exc
            counts.update(trials=1, inputs=len(table), errors=errors, queries=info['queries'],
                          restarts=info['restarts'], leaves=info['leaves'], nodes=info['nodes'],
                          higher_order=int(info['order'] > 1))
            if epsilon == 0:
                ratio = Fraction(info['leaves'], size)
                if best is None or best < ratio:
                    best = ratio
                    example = [v, size, info['leaves']]
    emit(n=n, begin=start, max_exact_ratio=str(best), witness=example, **counts)


def project(n):
    counts = Counter()
    for v in functions(n):
        table = tuple((v >> i) & 1 for i in range(1 << n))
        rows = tuple(tuple(direct_primes(table, b)) for b in range(2))
        records = pv.pairs(rows)
        for cell in product((0, 1, 2), repeat=n):
            masks = [sum(1 << j for j, x in enumerate(cell) if x == b) for b in range(3)]
            active = records
            for b in (0, 1):
                for bit in bits(masks[b]):
                    active = pv.survive(active, bit, b)
            projected = tuple(tuple(r & masks[2] for r in rows[b] if not r & masks[1-b])
                              for b in (0, 1))
            got = Counter((i, q & masks[2], p & masks[2]) for i, q, p in active)
            expected = Counter((p & q, q, p) for q in projected[0] for p in projected[1]
                               if (p & q).bit_count() == 1)
            demand(got == expected, 'missing parent or copied identity')
            for i, q, p in got:
                demand(table[masks[1] | p] and not table[masks[1] | (masks[2] ^ q)], 'forcing')
                demand(table[masks[1] | (p ^ i)] == 0, 'missing lower endpoint')
            counts.update(cells=1, retained=len(active), duplicates=len(active)-len(got))
    emit(n=n, **counts)


def decay():
    # Enumerate unordered tuples directly. Each coordinate has c labelled
    # occurrences, of which a specified first c' survive.
    counts = Counter()
    for n in range(1, 6):
        for options in product(((1, 0), (1, 1), (2, 0), (2, 1), (2, 2)), repeat=n):
            c, rem = (dict(enumerate(t)) for t in zip(*options))
            for order in range(1, n+1):
                e = pv.elementary(c, order)
                r = pv.elementary(rem, order)
                tally = Counter()
                for positions in combinations(range(n), order):
                    for labels in product(*(range(c[i]) for i in positions)):
                        tally[sum(a >= rem[i] for i, a in zip(positions, labels))] += 1
                kills = sum(k*a for k, a in tally.items())
                demand(sum(tally.values()) == e and tally[0] == r, 'tuple count')
                demand(r*(e*order)**order <= e*(e*order-kills)**order, 'decay')
                counts.update(cases=1, totals=e, deleted_members=kills, survivors=r)
    emit(**counts)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--dimension', type=int, choices=range(6))
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    parser.add_argument('--counts', action='store_true')
    opts = parser.parse_args()
    if opts.counts:
        decay()
        project(4)
    else:
        for n in (range(6) if opts.dimension is None else (opts.dimension,)):
            census(n, opts.start, opts.stop)
