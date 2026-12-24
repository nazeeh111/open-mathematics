"""Compare exact recovery and full-cube residuals with direct truth tables."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from json import dumps

from shadow import learn, recover, evaluate, fit, subsets
from trees import bits, demand, leaves, predict, summary
from verify import functions, minimum


def direct(table):
    # Truth-table reference. The entry at A of this table of derivatives
    # is the alternating sum over all subsets, with no interpolation loop.
    return {a: z for a in range(len(table)) if
            (z := sum((-1)**((a ^ u).bit_count()) * table[u] for u in subsets(a)))}


def force_all(table, mask, n):
    """Count minimum leaves probing the entire specified input set.

    The exterior has been fixed before this routine is called. When the
    table is constant an empty test set is the only one every tree reads.
    """
    @cache
    def rec(free, ones):
        if not free:
            return 1
        if table[ones] == table[ones | free]:
            return 0
        return min(rec(free ^ i, ones)+rec(free ^ i, ones | i) for i in bits(free))

    return sum(rec(mask, z) for z in subsets(((1 << n)-1) ^ mask))


def independent_fit(table, coordinates, masks):
    """Optimize over actual functions on the full cube. No polynomial keys."""
    allowed = set()
    for m in masks:
        for o in subsets(m):
            allowed.add(tuple(table[(x & ~m) | o] for x in range(len(table))))

    @cache
    def price(t):
        if min(t) == max(t):
            return 1
        if t not in allowed:
            return 1 << (coordinates+1)
        best = 1 << (coordinates+1)
        for j in range(coordinates):
            i = 1 << j
            u = tuple(t[x & ~i] for x in range(len(t)))
            if u == t:
                continue
            v = tuple(t[x | i] for x in range(len(t)))
            best = min(best, price(u)+price(v))
        return best

    return price(table)


def run(n, table, out):
    r = {}
    p, family = recover(n, table.__getitem__, stats=r)
    coeff = direct(table)
    demand(dict(p) == coeff, 'coefficient mismatch')
    support = {0} | {u for a in coeff for u in subsets(a)}
    demand(family == support, 'missing downward support')
    demand(all(evaluate(p, x) == b for x, b in enumerate(table)), 'incorrect expansion')
    full = (1 << n)-1
    dual = direct(tuple(table[full ^ x] for x in range(1 << n)))
    if coeff:
        demand(len(family) <= len(p)*len(dual), 'sparsity product bound')
        demand(family == {u for a in dual for u in subsets(a)}, 'wrong dual family')
    optimum = minimum(table)[0]
    if n <= 4:
        mass = [force_all(table, m, n) for m in range(len(table))]
        demand(sum(mass) <= optimum*(1 << n), 'total forced probability')
        for m in family:
            demand(mass[m]*(1 << r['degree']) >= 1 << n, 'degree threshold')
        for m in range(1 << n):
            demand(all(mass[m] <= mass[m ^ i] for i in bits(m)), 'nonhereditary')
    tree = fit(p, family, size=optimum)
    if n <= 4 or tree is None:
        expected = independent_fit(table, n, family)
        demand((expected == optimum) == (tree is not None), 'wrong coverage')
    if tree is not None:
        count, depth = summary(tree)
        demand(count == optimum and depth <= n, 'ordinary size')
        demand(all(predict(tree, x) == b for x, b in enumerate(table)), 'prediction')
    out.update(tables=1, all_inputs=len(table), fits=int(tree is not None), queries=r['queries'])
    for k, v in r['corrections'].items():
        out[k] += v


def crossing(x):
    raw = x & 31
    for i in range(5):
        if raw & ~(1 << i) == 1 << ((i-1) % 5) | 1 << ((i+1) % 5):
            return (x >> (5+i)) & 1
    return int(raw.bit_count() >= 3)


def extras():
    for n, moved in [(10, tuple(range(10))), (2071, tuple(195*i+281 for i in range(10)))]:
        report = {}
        seen = set()
        def ask(x):
            demand(0 <= x < 1 << n, 'invalid query')
            seen.add(x)
            return crossing(sum(((x >> pos) & 1) << i for i, pos in enumerate(moved)))
        t = learn(n, 22, ask, stats=report)
        demand(report['queries'] == len(seen), 'membership count')
        demand(t is not None and summary(t) == (22, 6), 'ten-bit cost')
        demand(report['masks'] == 112 and report['degree'] == 5, 'ten-bit shadow')
        for tested, ones, b in leaves(t):
            demand(ask(ones) == ask(ones | (((1 << n)-1) ^ tested)) == b, 'corner check')
        print(dumps(dict(case='cycle', n=n, leaf_corners=44, result=summary(t), **report),
                    sort_keys=True), flush=True)
    # G(x)=1 when 2*x3+x0+x1+x2 >= 3, substituting disjoint AND pairs.
    def gate(x):
        r = [int(x & 3 << (2*j) == 3 << (2*j)) for j in range(4)]
        return int(sum(r)+r[3] >= 3)
    table = tuple(map(gate, range(256)))
    p, family = recover(8, gate)
    optimum = minimum(table)[0]
    demand(optimum == 29, 'independent minimum')
    demand(independent_fit(table, 8, family) == 39, 'single-mask optimum')
    demand(learn(8, 29, gate) is None, 'false single-mask success')
    for k, target in [(1, 39), (2, 29)]:
        desc = {}
        t = learn(8, target, gate, k, stats=desc)
        demand(t is not None and summary(t)[0] == target, 'weighted threshold size')
        demand(all(predict(t, x) == b for x, b in enumerate(table)), 'threshold labels')
        print(dumps(dict(case='weighted', k=k, n=8, optimum=optimum, result=summary(t),
                         **desc), sort_keys=True), flush=True)


if __name__ == '__main__':
    opts = ArgumentParser()
    opts.add_argument('--dimension', type=int, choices=range(6))
    opts.add_argument('--start', type=int, default=0)
    opts.add_argument('--stop', type=int)
    opts.add_argument('--extra', action='store_true')
    a = opts.parse_args()
    if a.extra:
        extras()
    else:
        for n in range(6) if a.dimension is None else [a.dimension]:
            out = Counter(n=n)
            for j, v in enumerate(functions(n)):
                if j < a.start:
                    continue
                if a.stop is not None and j >= a.stop:
                    break
                try:
                    run(n, tuple(v >> x & 1 for x in range(1 << n)), out)
                except Exception as error:
                    raise ValueError(n, j, v) from error
            print(dumps(out, sort_keys=True), flush=True)
