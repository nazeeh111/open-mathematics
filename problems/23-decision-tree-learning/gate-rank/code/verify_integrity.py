"""Independent graph, trace and tree checks. --only and --start/--stop split a census."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, islice, product
from json import dumps
from math import comb
from random import Random

import integrity as vi
import prime_components as pc
from sections import subsets
from trees import bits, demand, leaves, predict, summary
from verify import functions, minimum
from verify_selector_exact import best


def graphs(n):
    edges = list(combinations(range(n), 2))
    for name in range(1 << len(edges)):
        yield vi.graph(n, [e for j, e in enumerate(edges) if name >> j & 1])


def exhaustive(adj):
    """Component sizes by repeated neighbor closure, independent of the DFS."""
    full = (1 << len(adj))-1
    answer = []
    for cut in range(full+1):
        unseen = full ^ cut
        largest = 0
        while unseen:
            a = unseen & -unseen
            while True:
                c = a
                for i, row in enumerate(adj):
                    if c >> i & 1:
                        a |= row & unseen
                if c == a:
                    break
            unseen ^= a
            largest = max(largest, a.bit_count())
        answer.append(largest)
    return tuple(answer)


def graph_checks(adj, info):
    n = len(adj)
    order = exhaustive(adj)
    for x, m in enumerate(order):
        demand(vi.evaluate(adj, x) == m, 'component check')
    optimum = min(x.bit_count()+m for x, m in enumerate(order))
    info['graphs'] += 1
    for u in (Fraction(1, n+1), Fraction(1, 2), Fraction(1)):
        for k, ell in product(range(n+1), repeat=2):
            ok = any(i.bit_count() <= k and m <= ell for i, m in enumerate(order))
            cut = vi.solve(adj, k, ell, u)
            demand(cut is not None or not ok, 'feasible budget missed')
            if cut is not None:
                demand(cut.bit_count() <= k and order[cut] <= ell*(1+u), 'bad split')
            info['solves'] += 1
            info['feasible'] += ok
            info['relaxed'] += cut is not None and not ok
        cut, level = vi.find(adj, u)
        score = cut.bit_count()+order[cut]
        demand(optimum <= score <= (1+u)*level and level <= optimum, 'ratio')
        info['approximations'] += 1
        info['strict'] += score > optimum


def regions(adj, root):
    n = len(adj)
    for a in range(1 << n):
        if not a & root:
            continue
        reach = root
        for _ in adj:
            for i, row in enumerate(adj):
                if reach >> i & 1:
                    reach |= row & a
        if a == reach:
            boundary = sum(1 << j for j, row in enumerate(adj)
                           if not a >> j & 1 and row & a)
            yield a, boundary.bit_count()


def cov_checks(adj, info):
    n = len(adj)
    full = (1 << n)-1
    info['graphs'] += 1
    for root in bits(full):
        true = dict(regions(adj, root))
        for mark in range(full+1):
            cost = {a: x+(a & mark).bit_count() for a, x in true.items()}
            least = min(cost.values())
            q, price = vi.minimum(adj, full, root, mark)
            demand(q in true and cost[q] == least == price, 'cut minimum')
            demand(all(a & q == a for a, x in cost.items() if x == least), 'maximality')
            info['minima'] += 1
            for b in range(n):
                for cap in range(n+1):
                    out = list(vi.cover(adj, full, root, mark, b, cap))
                    demand(len(out) <= comb(b+cap, b), 'prefix coding')
                    demand(all(true[x] <= b and cost[x] <= cap for x in out), 'invalid enlargement')
                    for a in true:
                        if true[a] <= b and cost[a] <= cap:
                            demand(any(x & a == a and true[x] <= true[a] and cost[x] <= cost[a]
                                       for x in out), 'incomparable bound')
                            info['dominated'] += 1
                    info['cover_calls'] += 1
                for j in range(mark.bit_count()+1):
                    out = list(vi.trace_list(adj, full, root, mark, b, j, Counter()))
                    demand(len(out) <= comb(2*b+j, b)*comb(b+j, b), 'trace count')
                    demand(all((a & mark) in out for a in true
                               if true[a] <= b and (a & mark).bit_count() == j), 'trace missing')
                    info['trace_checks'] += 1


@lru_cache(20000)
def integrity(adj):
    return min(x.bit_count()+m for x, m in enumerate(exhaustive(adj)))


def signgraph(n, truth, label):
    """Only use actual two-bit cofactors, no prime table."""
    edges = []
    for i, j in combinations(range(n), 2):
        a, b = 1 << i, 1 << j
        for y in subsets(((1 << n)-1) ^ a ^ b):
            if tuple(truth[y | z] for z in (0, a, b, a | b)) == (0, 1-label, 1-label, 1):
                edges.append((i, j))
                break
    return vi.graph(n, edges)


def learning(table, info):
    n = len(table).bit_length()-1
    opt = minimum(table)[0]
    values = [integrity(signgraph(n, table, b)) for b in (0, 1)]
    info['tables'] += 1
    for signs in ((0,), (1,), (1, 0)):
        cap = min(values[b] for b in signs)
        log = {}
        asked = []
        def query(z):
            demand(0 <= z < len(table), 'word')
            asked.append(z)
            return table[z]
        t = pc.learn(n, opt, Fraction(1, 3), query, cap=cap, signs=signs, stats=log)
        demand(t is not None and all(predict(t, x) == y for x, y in enumerate(table)),
               'exact tree')
        count = sum(1 for _ in leaves(t))
        demand(count == log['leaves'] <= (1 << log['controls'])*(n+1)*opt, 'price')
        demand(len(set(asked)) == len(asked) == log['queries'] <= (n+1)*opt, 'oracle')
        demand(log['largest_cell'] <= opt+1 and log['level'] <= cap, 'gap')
        info['runs'] += 1
        info['queries'] += len(asked)
        info['words'] += len(table)
        info['occurrences'] += count
        info['blowups'] += count > opt
        info['dual'] += log['orientation'] == 0
        info['max_queries'] = max(info['max_queries'], len(asked))


def serial(a, b, info):
    """Independent optima over arbitrary interleavings of the two blocks."""
    t = tuple(x | y for y in b for x in a)
    p = best(a, 0)*best(b, 0)
    demand(best(t, 0) == p, 'multiplication')
    info['pairs'] += 1
    info['words'] += len(t)
    info['max_product'] = max(p, info['max_product'])


def tables(n):
    for f in functions(n):
        yield tuple((f >> j) & 1 for j in range(1 << n))


def thinning_checks(adj, info):
    n = len(adj)
    full = (1 << n)-1
    if n < 2:
        return
    for root in bits(full):
        true = dict(regions(adj, root))
        for b in (1, 2):
            # Stress the first crossing with small experimental cutoffs.
            for upper, lower, x, y, cutoff in (
                (1, 2, 0, 1, 2), (1, 3, 1, 2, 3), (2, 3, 1, 2, 3),
                (1, 3, 0, 2, 3), (1, 2, 1, 1, 2),
            ):
                log = Counter()
                keep = vi.thinning(adj, full, root, b, full, upper, lower, x, y, cutoff, log)
                info['trials'] += 1
                info['insertions'] += log['insertions']
                if keep is None:
                    # A failed experimental test must have paid at least one.
                    demand(not log['certified'], 'missed certificate')
                    info['rejected'] += 1
                    continue
                info['passed'] += 1
                for a, price in true.items():
                    if price > b:
                        continue
                    j, end = a.bit_count(), (a & keep).bit_count()
                    demand((j > upper or end <= x) and (j < lower or end >= y), 'truncation')
                    info['large'] += j > cutoff
                    info['new_at_cutoff'] += j > cutoff >= end


def fixtures(info):
    # A feasible 1-vertex cut with three arms. A higher-degree decoy
    # prevents the first vertex-deletion trial from ending the search.
    ell = 129
    n = 1+3*ell
    edges = [(0, j) for j in (2, 3, 4)]
    for arm in range(3):
        j = arm*ell
        edges += [(i, i+1) for i in range(j, j+ell-1)]
        edges.append((j, n-1))
    adj = vi.graph(n, edges)
    for mode in (False, True):
        log = Counter()
        cut = vi.solve(adj, 1, ell, randomized=mode, rng=Random(57) if mode else None,
                       stats=log)
        demand(cut is not None and cut.bit_count() <= 1 and vi.evaluate(adj, cut) <= 2*ell,
               'three arms')
        demand(log['samples'] == int(mode) and log['replacement'], 'mode not reached')
        info.update(log)
    demand(vi.sampling_exponent(128, 1, Fraction(1)) is None, 'small interface')
    demand(vi.sampling_exponent(129, 1, Fraction(1)) == 1, 'power rounding')
    demand(vi.sampling_exponent(256, 1, Fraction(1)) == 2, 'exact power')
    # Extremely unlucky all-clear marks discard the whole component.
    class Clear:
        @staticmethod
        def getrandbits(h):
            return (1 << h)-1
    failure = Counter()
    cut = vi.solve(adj, 1, ell, randomized=True, rng=Clear(), stats=failure)
    demand(cut is None and failure['samples'] == failure['rounds'] == 8,
           'failed branches and independent retry count')
    info['failed_samples'] = failure['samples']
    # Arbitrary-bit masks and a depth beyond Python's recursion bound.
    for z in (0, 1):
        log = Counter()
        m = 1250
        groups = tuple(bits((1 << m)-1))
        tree = pc.compile_cells(m, m+1, groups, 0, groups, z, log)
        demand(summary(tree) == (m+1, m) and sum(1 for _ in leaves(tree)) == m+1,
               'deep build')
        for x in (0, 1, 1 << (m-1), (1 << m)-1):
            demand(predict(tree, x) == (int(x == (1 << m)-1) if z else int(x != 0)),
                   'deep dual')
        info['deep_leaves'] += m+1
    unit = pc.learn(1, 2, Fraction(1, 2), bool, cap=2)
    demand([predict(unit, x) for x in (0, 1)] == [0, 1], 'loose cap')
    demand(pc.learn(1, 2, Fraction(1, 2), bool, cap=0) is None, 'insufficient cap')
    n = 12
    def oracle(x):
        return int(any((x >> j) & 7 == 7 for j in (0, 3, 6, 9)))
    for dual in (0, 1):
        def target(x):
            return (1-oracle(4095 ^ x)) if dual else oracle(x)
        log = {}
        tree = pc.learn(n, 121, Fraction(1, 10), target, cap=3, stats=log)
        demand(tree is not None and all(predict(tree, x) == target(x) for x in range(4096)),
               'tribes')
        demand(log['leaves'] == 121 and log['orientation'] == 1-dual, 'orientation')
        info['tribes_queries'] += log['queries']
        info['tribes_leaves'] += sum(1 for _ in leaves(tree))


def run():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('mode', choices=('cover', 'thin', 'graph', 'learn', 'serial', 'cases'))
    parser.add_argument('--only', type=int)
    parser.add_argument('--start', type=int, default=0)
    parser.add_argument('--stop', type=int)
    args = parser.parse_args()
    if args.mode == 'cases':
        data = Counter()
        fixtures(data)
        print(dumps(dict(mode='cases', **data), sort_keys=True), flush=True)
        return
    end = {'graph': 5, 'cover': 4, 'thin': 4, 'learn': 5, 'serial': 3}[args.mode]
    for n in ([args.only] if args.only is not None else range(end+1)):
        results = Counter()
        if args.mode == 'serial':
            stream = product(tables(n), repeat=2)
        elif args.mode == 'learn':
            stream = tables(n)
        else:
            stream = graphs(n)
        for obj in islice(stream, args.start, args.stop):
            if args.mode == 'serial':
                serial(*obj, results)
            else:
                {'learn': learning, 'cover': cov_checks, 'thin': thinning_checks,
                 'graph': graph_checks}[args.mode](obj, results)
        print(dumps(dict(mode=args.mode, n=n, start=args.start, stop=args.stop, **results),
                    sort_keys=True), flush=True)


if __name__ == '__main__':
    run()
