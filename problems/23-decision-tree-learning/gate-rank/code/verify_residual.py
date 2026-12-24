"""Recompute unavoidable probabilities, edge assembly and projection costs."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from json import dumps

from residual import assemble, collect, learn, weight
from shadow import subsets
from trees import bits, demand, predict, summary
from verify import functions, minimum
from verify_shadow import crossing, direct, force_all


def reference(table, mask):
    """The true optimum on the whole cube, with a terminal penalty of
    one if all bits in mask were tested. This allows arbitrary order.
    """
    n = len(table).bit_length()-1

    @cache
    def cost(free, ones):
        if not mask & free:
            return 1 << free.bit_count()
        if table[ones] == table[ones | free]:
            return 0
        return min(cost(free ^ i, ones)+cost(free ^ i, ones | i) for i in bits(free))
    return cost((1 << n)-1, 0)


def census():
    for n in range(5):
        out = Counter(n=n)
        words = tuple(range(1 << n))
        for v in functions(n):
            table = tuple(v >> x & 1 for x in words)
            size, _ = minimum(table)
            for m in words:
                opt = reference(table, m)
                measured = weight(m, words, table.__getitem__, False)
                lower = weight(m, words, table.__getitem__, True)
                demand(measured == Fraction(opt, len(words)), 'unrestricted order')
                demand(opt == force_all(table, m, n), 'exterior-first minimization')
                demand(lower <= measured, 'spectral lower bound')
                out['gaps'] += int(lower == 0 and opt > 0)
                out['masks'] += 1
            if n <= 3:
                for mode in (False, True):
                    t = learn(n, size, Fraction(1, 7), table.__getitem__,
                              Fraction(1, 4**n), fourier=mode, seed=804)
                    demand(t is not None and summary(t)[0] == size, 'small fit')
                    demand(all(predict(t, x) == y for x, y in enumerate(table)), 'small error')
                    out['fits'] += 1
            out['tables'] += 1
        print(dumps(out, sort_keys=True), flush=True)


def separate():
    # Real sampling in the exterior optimization. The target is a
    # monotone three-variable function scattered over a 21-bit cube.
    n = 21
    a, b, c = 1 << 1, 1 << 7, 1 << 17

    @cache
    def oracle(x):
        demand(0 <= x < 1 << n, 'bad membership')
        return int(bool((x & a) or (x & b and x & c)))
    report = {}
    family = collect(n, 4, Fraction(1, 4), oracle, seed=86481, stats=report)
    demand(report['batch'] < 1 << n, 'sample did not run')
    demand(family == frozenset(subsets(a | b | c)), 'wrong sampled family')
    print(dumps(dict(case='sample', n=n, queries=oracle.cache_info().misses, **report),
                sort_keys=True), flush=True)

    # One approximate transition actually needs the alternative to
    # selecting the same repeated answer. Here we save three leaves.
    v = 4001426048
    table = tuple(v >> x & 1 for x in range(32))
    demand(all(table[x] <= table[x | 1 << j] for x in range(32) for j in range(5)),
           'monotonicity')
    r = {}
    t = assemble(5, 8, 5, table.__getitem__, (0, 1, 2, 4, 8, 16), tuple(range(32)), stats=r)
    err = Fraction(sum(predict(t, x) != y for x, y in enumerate(table)), 32)
    demand(err == Fraction(3, 32) <= Fraction(r['edge_cost']), 'edge upper bound')
    demand(r['expanded'] == 8 and r['written'] == 5 and r['rebound'] == 1,
           'repeated projection')
    print(dumps(dict(case='repeated', positive=sorted(m for m in direct(table)
               if all(not table[m ^ i] for i in bits(m))), error=str(err), **r),
               sort_keys=True), flush=True)

    # A collector accepting just the empty mask has no general guarantee.
    majority = lambda x: int(x.bit_count() >= 2)
    r = {}
    demand(learn(3, 6, Fraction(1, 16), majority, 1, fourier=True, stats=r) is None,
           'missed explicit rejection')
    print(dumps(dict(case='validation', **r), sort_keys=True), flush=True)


def cycle():
    for mode in (False, True):
        stats = {}
        t = learn(10, 22, Fraction(1, 8), crossing, Fraction(1, 1024),
                  fourier=mode, seed=417, stats=stats)
        demand(t is not None and summary(t) == (22, 6), 'cycle optimum')
        demand(all(predict(t, x) == crossing(x) for x in range(1024)), 'cycle accuracy')
        print(dumps(dict(case='cycle', fourier=mode, **stats), sort_keys=True), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--cycle', action='store_true')
    args = parser.parse_args()
    if args.cycle:
        cycle()
    else:
        census()
        separate()
