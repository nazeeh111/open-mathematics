"""Tests of the sparse residual option, including the price thresholds.

All graph tests compare with exhaustive deletion, without using a library
for graph algorithms. The orientation or sparsity certificate is not given
to the learner.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, islice, product
from json import dumps

import sections as sc
import slot_search as ss
from trees import bits, demand, leaves, predict, summary
from verify import functions
from verify_sections import run


def graphs(n, start, stop):
    out = Counter(n=n)
    m = (1 << n)-1
    pairs = list(combinations(range(n), 2))
    trials = [(1,)*n, tuple(range(1, n+1)), tuple(1 << i for i in range(n))]
    for raw in range(start, min(1 << len(pairs), stop if stop is not None else 1 << len(pairs))):
        edges = tuple((1 << i) | (1 << j) for j0, (i, j) in enumerate(pairs) if raw >> j0 & 1)
        # A set is admissible only if all of its subsets satisfy the bound.
        valid = {0: True}
        for x in range(1, m+1):
            valid[x] = (sum(x & e == e for e in edges) <= x.bit_count() and
                        all(valid[x ^ i] for i in bits(x)))
        for w in trials:
            costs = {1 << i: a for i, a in enumerate(w)}

            def weight(s):
                return sum(costs[i] for i in bits(s))

            before = [0, 1, m & 3]
            for picked in before:
                best = min(weight(y ^ picked) for y in range(m+1)
                           if y & picked == picked and valid[m ^ y])
                got = sc.sparsify((edges[::2], edges[1::2]), costs, picked, 1)
                demand(got & picked == picked and weight(got ^ picked) <= 4*best, 'loss')
                live = m ^ got
                for x in range(1, m+1):
                    if x & ~live:
                        continue
                    demand(min(sum(e & i != 0 and e & x == e for e in edges)
                               for i in bits(x)) <= 4, 'no 4-degenerate order')
                out.update(trials=1, nonempty=int(got != picked))
        out['graphs'] += 1
    print(dumps(out, sort_keys=True), flush=True)


def hereditary(table, n):
    # A restriction contributes if its alternating sum is nonzero on all
    # *relevant* slots. Determine relevance independently by paired flips.
    for pattern in product((-1, 0, 1), repeat=n):
        words = [x for x in range(1 << n) if all(a == -1 or a == (x >> i & 1)
                                                 for i, a in enumerate(pattern))]
        indices = [i for i, a in enumerate(pattern) if a == -1]
        unused = sum(1 << i for i in indices if all(table[x] == table[x ^ (1 << i)]
                                                     for x in words))
        if any(table[x] != table[words[0]] for x in words):
            if not sum(table[x]*(-1)**x.bit_count() for x in words if not x & unused):
                return False
    return True


def coeff(n, start, stop):
    out = Counter(n=n)
    for raw in islice(functions(n), start, stop):
        table = tuple(raw >> x & 1 for x in range(1 << n))
        wanted = hereditary(table, n)
        got = sc.nonzero(table.__getitem__, 0, (1 << n)-1)
        demand(wanted == got, 'hidden restriction')
        out.update(trials=1, excluded=int(not got))
    print(dumps(out, sort_keys=True), flush=True)


def thresholds():
    out = Counter()
    # Work in binary logarithms. For each affordable forcing path test
    # the first unused scale interval and exclude every false high request.
    for r in (2, 3, 4):
        for q in (1, 3):
            ratios = [(r+2)**j*q for j in range(r+2)]
            pool = sorted({0, 1, *(p for z in ratios for p in (z, z+1))})
            for w in product(pool, repeat=r):
                a = next(u for u in ratios[:-1] if all(not u < t <= (r+2)*u for t in w))
                limit = (r+2)*a
                large = [t for t in w if t > limit]
                for slack in (0, q):
                    v = sum(w)+slack
                    demand(v-sum(large) <= q+r*a < limit, 'gap')
                    demand(v < sum(large)+limit+1, 'extra heavy slot')
                    out.update(trials=1, late=int(a > q))
                    out['max_ratio'] = max(out['max_ratio'], a//q)
    print(dumps(out, sort_keys=True), flush=True)


def examples():
    keys = (3, 5, 6, 9, 10, 12)

    def cyclic(x):
        b = x & 15
        if b.bit_count() != 2:
            return b.bit_count() > 2
        start = keys.index(b)
        return sum((x >> (4+(start+j) % 6)) & 1 for j in range(3)) >= 2

    two = run('cycle', 10, 46, cyclic)
    three = run('cycle', 10, 46, cyclic, cap=3)
    demand(three['executed_mixed'] == 1 and three['max_section'] == 3, 'unused mixed plan')
    demand(three['compile_width'] < two['compile_width'], 'cycle budget')

    # These six triples cover every pair on six data. The degree-four
    # removal test gets stuck, and the simultaneous deductions must run.
    rows = ((0, 1, 2), (0, 1, 3), (2, 3, 4), (2, 3, 5), (4, 5, 0), (4, 5, 1))

    def dense(x):
        c = x & 15
        if c.bit_count() != 2:
            return c.bit_count() > 2
        return sum(x >> (4+i) & 1 for i in rows[keys.index(c)]) >= 2

    check = run('dense', 10, 46, dense, cap=3)
    demand(check['augmented'] == 1 and check['max_section'] == 0 and
           check['executed_mixed'] == 1 and check['compile_width'] == 16 and
           check['positives'] == check['negatives'] == 22 and not check['errors'],
           'augmentation')

    # Ten addresses, using each triple on five data. Every data pair is an edge.

    def triples(x):
        c = x & 31
        if c.bit_count() != 2:
            return c.bit_count() > 2
        return ((x >> 5) & (31 ^ c)).bit_count() >= 2

    run('triples', 10, 82, triples, cap=3)

    # Three successive deductions matter. Reinstating original weights
    # at every step would give 12, while the residual weights give 13.
    costs = {1 << i: w for i, w in enumerate((11, 17, 8, 13, 20, 20, 20, 20))}
    rows8 = tuple(i | j for i, j in combinations(costs, 2) if i | j != 3)
    picked = sc.sparsify((rows8, ()), costs, 0, 1)
    demand(picked == 13, 'lost weights between deductions')
    print(dumps(dict(case='eight', picked=picked), sort_keys=True), flush=True)


def local():
    """Deliberately test exhausted local allowances before the theorem's limit."""
    def f(x):
        u = (x & 7).bit_count() >= 2
        for j in range(2):
            z = (x >> (3+4*j)) & 15
            a, b = bool(z & 1), bool(z & 2)
            u = (a and b) or (a and u and bool(z & 4)) or (b and bool(z & 12))
        return int(u)

    n = 11
    active = (1 << n)-1
    pair = sc.recover(n, 18, f)
    interrupted = False
    for h in range(1, n+1):
        out = Counter(allowance=h)
        p = sc.plan(pair, active, h, n, 2, out, 1)
        tree = ss.write(p, active, h, out)
        demand(summary(tree) == (out['leaves'], out['depth']), 'count')
        wrong = sum(predict(tree, x) != f(x) for x in range(1 << n))
        possible = 0
        for used, lo, ans in leaves(tree):
            if not f(lo) == f(lo | (active ^ used)) == ans:
                demand(not ans and used.bit_count() == h, 'early termination')
                possible += 1
        demand(possible <= out['cutoffs'] and wrong <= possible << (n-h), 'cutoff mass')
        demand(out['max_mistakes'] <= p.fee, 'prefix fee')
        interrupted |= wrong > 0 and out['cutoffs'] > 0
        print(dumps(dict(allowance=h, leaves=out['leaves'], cutoffs=out['cutoffs'],
                         errors=wrong, fee=p.fee), sort_keys=True), flush=True)
    demand(interrupted and wrong == 0, 'incomplete horizon sweep')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    group = p.add_mutually_exclusive_group()
    group.add_argument('--graphs', action='store_true')
    group.add_argument('--local', action='store_true')
    group.add_argument('--coeff', action='store_true')
    group.add_argument('--thresholds', action='store_true')
    p.add_argument('--only', type=int)
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    a = p.parse_args()
    if a.local:
        local()
    elif a.graphs:
        graphs(5 if a.only is None else a.only, a.start, a.stop)
    elif a.coeff:
        coeff(4 if a.only is None else a.only, a.start, a.stop)
    elif a.thresholds:
        thresholds()
    else:
        examples()
