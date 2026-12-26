"""Independent checks of the exact learner on actual hidden count groups."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, islice
from json import dumps
from math import comb, prod
from unittest.mock import patch

from count_classes import expand, groups, learn, measure
from trees import bits, demand, leaves, predict, summary
from verify import functions, minimum
from verify_gates import direct_primes


def exhaustive(n, word, s, totals):
    full = (1 << n)-1
    pair = tuple(set(direct_primes(word, b)) for b in (0, 1))
    parts = groups(pair) if min(word) != max(word) else ()
    relevant = sum(i for i in bits(full) if any(word[x] != word[x ^ i] for x in range(1 << n)))
    demand(relevant == sum(g.mask for g in parts), 'support')
    for i, j in combinations(bits(relevant), 2):
        symmetry = all(word[x] == word[x ^ i ^ j] for x in range(1 << n) if x & i and not x & j)
        demand(symmetry == any(g.mask & i and g.mask & j for g in parts), 'exchange test')
    for g in parts:
        crossings = {(x & g.mask).bit_count() for x in range(1 << n)
                     if word[x] and any(not word[x ^ i] for i in bits(x & g.mask))}
        demand(set(g.levels) == crossings, 'thresholds')
    cap = sum(prod(v.price for v in sub) for k in range(len(parts)+1)
              for sub in combinations(parts, k) if prod(v.reserve for v in sub) <= s)
    demand(cap == measure(parts, s), 'set sum')
    info = {}
    # Watch actual ordinary proposals, including every failed one.
    sizes = []

    def checked(*args):
        trial = expand(*args)
        size, depth = summary(trial)
        demand(size <= cap and depth <= n, 'individual candidate')
        sizes.append(size)
        return trial

    with patch('count_classes.expand', checked):
        tree = learn(n, s, word.__getitem__, info)
    demand(len(sizes) == info.get('passes', 0), 'missing proposal')
    demand(sum(2*k-1 for k in sizes) == info.get('nodes', 0), 'expanded nodes')
    demand(all(predict(tree, x) == y for x, y in enumerate(word)), 'wrong prediction')
    count, depth = summary(tree)
    demand(count <= cap and depth <= n, 'output bound')
    demand(info.get('largest_table', 0) <= cap, 'state bound')
    demand(info.get('nodes', 0) <= info.get('passes', 0)*(2*cap-1), 'all passes')
    totals.update(functions=1, inputs=len(word), leaves=count, **info)
    totals['max_passes'] = max(totals['max_passes'], info.get('passes', 0))
    totals['max_table'] = max(totals['max_table'], info.get('largest_table', 0))


def sweep(n, start, stop):
    totals = Counter(n=n)
    for j, mask in enumerate(islice(functions(n), start, stop), start):
        word = tuple((mask >> x) & 1 for x in range(1 << n))
        try:
            exhaustive(n, word, minimum(word)[0], totals)
        except Exception as e:
            raise ValueError(n, j, mask) from e
    print(dumps(totals, sort_keys=True), flush=True)


def check(blocks, gate, s, case, n=None):
    if n is None:
        n = sum(blocks).bit_length()
    full = (1 << n)-1
    queries = 0

    def label(x):
        return int(gate([(x & g).bit_count() for g in blocks]))

    def oracle(x):
        nonlocal queries
        queries += 1
        demand(0 <= x <= full, 'bad query')
        return label(x)
    info = {}
    tree = learn(n, s, oracle, info)
    demand(queries == info['queries'], 'query count')
    for used, ones, b in leaves(tree):
        demand(label(ones) == label(ones | (full ^ used)) == b, 'corner check')
    count, depth = summary(tree)
    if n <= 16:
        demand(all(predict(tree, x) == label(x) for x in range(1 << n)), 'full cube')
    if case == 'backtrack':
        demand(info.get('failed', 0) > 0, 'failed choice fixture')
    print(dumps(dict(case=case, size=s, n=n, leaves=count, depth=depth, **info), sort_keys=True),
          flush=True)


def fixtures():
    # The first two hidden classes can switch at consecutive thresholds.
    g = [sum(1 << i for i in range(j, 12, 3)) for j in range(3)]
    def nested(t):
        a, b, c = t
        return (a >= 2 and b >= 3) or (a >= 3 and b >= 2) or (a >= 2 and c >= 2)
    check(g, nested, 1 << 12, 'consecutive', 13)
    # Increasing selectors. One high group selects a data group.
    # Two high groups force one. The logical comparison uses all
    # control groups and at most one data group.
    for r, m in [(2, 3), (3, 3), (2, 5)]:
        g = [sum(1 << j for j in range(i, 2*r*m, 2*r)) for i in range(2*r)]
        def gate(t):
            active = [j for j in range(r) if 2*t[j] > m]
            return len(active) >= 2 or bool(active and 2*t[active[0]+r] > m)
        # A single majority scan has exactly 2*binom(m,(m+1)//2) leaves.
        check(g, gate, (2*comb(m, (m+1)//2))**(r+1), 'selector')
    # The controls come last. Asking both data groups exceeds the
    # reserve budget since 10*10 > 72. The comparison can read both
    # controls and then at most one threshold at three, with 35 leaves.
    def selection(t):
        a, b, x, y = t
        return (x and y) or (x and a >= 3) or (y and b >= 3)
    check([63, 63 << 6, 1 << 12, 1 << 13], selection, 72, 'backtrack')
    # A long group with one crossing near an end.
    check([(1 << 91)-1], lambda t: t[0] >= 2, 92*91//2, 'low threshold')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--fixtures', action='store_true')
    p.add_argument('--through', type=int, default=4)
    p.add_argument('--only', type=int)
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    args = p.parse_args()
    if args.fixtures:
        fixtures()
    elif args.only is None:
        for n in range(args.through+1):
            sweep(n, 0, None)
    else:
        sweep(args.only, args.start, args.stop)
