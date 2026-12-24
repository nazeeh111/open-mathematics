"""Reconstruct all modules directly and check every returned conflict pair."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from json import dumps

from combined import learn, trial
from trees import bits, demand, leaves, predict, summary
from verify import functions, graph, minimum, packing
from verify_optimum import optimum, subsets


def price_table(table, n):
    """Entry (i,j) is the least class limit admitting a module through i,j."""
    full = (1 << n)-1
    prices = [[n+1]*n for _ in range(n)]
    for g in range(1, full+1):
        if g.bit_count() < 2:
            continue
        active = {tuple(table[y | x] for x in subsets(g))
                  for y in subsets(full ^ g) if table[y] != table[y | g]}
        if len(active) > 1:
            continue
        price = optimum(next(iter(active))) if active else 1
        for i in bits(g):
            for j in bits(g):
                a, b = i.bit_length()-1, j.bit_length()-1
                prices[a][b] = min(prices[a][b], price)
    return prices


def case(n, table, stats, limit):
    size, _ = minimum(table)
    G = graph(table, n)
    prices = price_table(table, n)
    def matching(h):
        return packing([sum(j for j in bits(S) if prices[i][j.bit_length()-1] > h)
                        for i, S in enumerate(G)])

    def ask(x):
        return table[x]

    def trace(free, ones, live, pins, edge):
        i, j = edge.i.bit_length()-1, edge.j.bit_length()-1
        demand(G[i] & edge.j and prices[i][j] > limit, 'conflict lies inside an allowed module')
        demand(not live & ~free and not ones & free, 'traced coordinates')
        stats['conflicts'] += 1
        stats['strict_restrictions'] += int(free != live)
        stats['nonzero_pins'] += int(bool(pins))
        # Verify the two witnesses at the *temporary* restriction.
        for mask, b in ((edge.positive, 1), (edge.negative, 0)):
            z = ones | (pins & free) | (mask if b else live ^ mask)
            demand(not mask & ~live and table[z] == b and
                   all(table[z ^ a] != b for a in bits(mask)), 'witness mismatch')

    report = {}
    k = matching(limit)
    t = trial(n, size, Fraction(1, 4), ask, limit, trace=trace, stats=report)
    demand(report['max_pairs'] <= k and report['regions'] <= 4**k, 'matching')
    demand(report['calls'] <= (4**(k+1)-1)//3, 'total calls')
    count, depth = summary(t)
    demand(all(predict(t, x) == b for x, b in enumerate(table)), 'initial pins leaked')
    demand(depth <= n and count <= 1 << n, 'unfolding')
    stats.update(dict(trials=1, assignments=len(table), regions=report['regions']))
    stats['max_depth'] = max(stats['max_depth'], depth)
    stats['max_leaves'] = max(stats['max_leaves'], count)
    if n <= 4:
        report = {}
        u = learn(n, size, Fraction(1, 4), ask, stats=report)
        best = min(h-1+matching(h) for h in range(1, max(n, 1)+1))
        demand(report['budget']+report['h']-1 <= best, 'trial budgets')
        demand(all(predict(u, x) == b for x, b in enumerate(table)), 'combined fit')
        summary(u)


def address(a):
    mid = [x for x in range(1 << a) if x.bit_count() == a//2]
    n = a + 3*len(mid)
    full = (1 << n)-1

    def ask(x):
        z = x & ((1 << a)-1)
        if z in mid:
            return int((x >> (a+3*mid.index(z)) & 7).bit_count() >= 2)
        return int(z.bit_count() > a//2)

    def trace(free, ones, live, pins, edge):
        demand(min(edge.i, edge.j) < 1 << a, 'pair misses address set')

    s = 2**a + 5*len(mid)
    r = {}
    tree = trial(n, s, Fraction(1, 4), ask, 1, a, stats=r, trace=trace)
    demand(tree is not None, 'failed address budget')
    for mask, ones, label in leaves(tree):
        demand(ask(ones) == label == ask(ones | (full ^ mask)), 'address classification')
    print(dumps(dict(case='address', bits=a, size=s, n=n, tree=summary(tree), stats=r),
                sort_keys=True), flush=True)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--dimension', type=int, choices=range(6))
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    p.add_argument('--limit', type=int, default=1)
    p.add_argument('--address', action='store_true')
    args = p.parse_args()
    if args.address:
        for a in (2, 4):
            address(a)
    else:
        for d in range(6) if args.dimension is None else [args.dimension]:
            out = Counter(n=d, h=args.limit)
            for i, v in enumerate(functions(d)):
                if i < args.start:
                    continue
                if args.stop is not None and i >= args.stop:
                    break
                try:
                    case(d, tuple(v >> x & 1 for x in range(1 << d)), out, args.limit)
                except Exception as exc:
                    raise ValueError((d, i, v)) from exc
            print(dumps(out, sort_keys=True), flush=True)
