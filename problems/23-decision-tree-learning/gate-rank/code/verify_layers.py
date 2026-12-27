"""End layers, genuine controls and accuracy checks with ordinary expansions."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, islice
from json import dumps
from math import comb

import frequent as f
from trees import bits, demand, leaves, predict, summary
from verify import minimum
from verify_integrity import tables


def check(n, start, stop):
    stats = Counter()
    for table in islice(tables(n), start, stop):
        size = minimum(table)[0]
        r = size//2
        asked = []
        def label(x):
            asked.append(x)
            return table[x]
        info = {}
        tree = f.layers(n, size, label, info)
        expected = {x for x in range(1 << n) if min(x.bit_count(), n-x.bit_count()) <= r}
        demand(len(asked) == len(expected) == f.layer_count(n, size)
               and set(asked) == expected, 'prescribed layers')
        demand(all(predict(tree, x) == y for x, y in enumerate(table)), 'sign recovery')
        a = [x for x, y in enumerate(table) if y and all(not table[x ^ i] for i in bits(x))]
        b = [x for x, y in enumerate(table) if not y and
             all(table[x | i] for i in bits(((1 << n)-1) ^ x))]
        demand(len(a)+len(b) <= size and info['negative' if info['dual'] else 'positive']
               == (len(b) if info['dual'] else len(a)), 'complete sign')
        demand(info['depth'] < size and info['leaves'] == sum(1 for _ in leaves(tree)), 'tree')
        stats.update(tables=1, words=1 << n, queries=len(asked), dual=info['dual'],
                     smaller=int(len(asked) < 1 << n), lost=int(len(a) > info['positive']
                     or len(b) > info['negative']))
    print(dumps(dict(n=n, start=start, stop=stop, **stats), sort_keys=True), flush=True)


def tight(r):
    """Adjacent middle words are exactly the two possible disagreements."""
    n = 2*r
    full = (1 << n)-1
    words = tuple(y for y in range(1 << n) if y.bit_count() == r)
    comparisons = 0
    for u, v in combinations(words, 2):
        if (u ^ v).bit_count() != 2:
            continue
        common = u & v
        def rule(x, avoid):
            return (x & common) == common and bool(x & (full ^ avoid))
        diff = {x for x in range(1 << n) if rule(x, u) != rule(x, v)}
        demand(diff == {u, v}, 'end-layer lower bound')
        comparisons += 1
    demand(2*comparisons == comb(n, r)*r*r, 'edge count')
    return comparisons


def cases():
    stats = Counter()
    for size, bits1 in ((1, 0), (2, 1), (4, 3), (6, 5)):
        # Hidden OR terms at high and low coordinates in a 63-bit domain.
        n = 63
        mask = sum(1 << (13*j+2) for j in range(bits1))
        for dual in (0, 1):
            def rule(x):
                return int((x & mask) == mask if dual else bool(x & mask))
            info = {}
            tree = f.learn(n, size, Fraction(1, 2), rule, stats=info)
            method, cost = f.sample_bound(n, size, Fraction(1, 2))
            demand(method == 'layers' and info['queries'] == cost, 'wide preflight')
            demand(all(rule(x) == predict(tree, x) for x in f.subsets(mask)), 'wide word')
            demand(summary(tree) == (1 << bits1, bits1), 'wide expansion')
            stats.update(wide_runs=1, calls=cost, relevant_words=1 << bits1)
    for dual in (0, 1):
        def star(x):
            word = 63 ^ x if dual else x
            return int(bool(word & 1 and word >> 1)) ^ dual
        info = {}
        tree = f.learn(6, 7, Fraction(1, 4), star, cap=2, stats=info)
        demand(info['controls'] == 1 and info['cells'] == 2 and info['dual'] == dual,
               'star control')
        demand(all(predict(tree, x) == star(x) for x in range(64)), 'star labels')
        demand(f.learn(6, 7, Fraction(1, 4), star, cap=1) is None, 'strict cap')
        stats.update(control_branches=info['cells'], control_leaves=info['leaves'])
    info = {}
    tree = f.learn(7, 8, Fraction(1, 2), bool, stats=info)
    errors = sum(bool(x) != predict(tree, x) for x in range(128))
    demand(tree == 1 and errors == 1 and info['small_product'] == 1, 'small product')
    stats.update(approximate_errors=errors, approximate_words=128)
    for r in range(1, 6):
        stats['middle_edges'] += tight(r)
    print(dumps(dict(stats), sort_keys=True))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--only', type=int)
    parser.add_argument('--cases', action='store_true')
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    options = parser.parse_args()
    if options.cases:
        cases()
    else:
        for n in ([options.only] if options.only is not None else range(1, 6)):
            check(n, options.start, options.stop)
