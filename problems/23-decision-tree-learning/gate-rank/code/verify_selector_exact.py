"""Exact selector tests. The census and price checks accept half-open slices."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import islice, product
from json import dumps

import sandwich as sn
import selector_exact as se
from sections import subsets
from trees import bits, demand, leaves, predict, summary
from verify import functions, minimum
from verify_priority import evaluate


@lru_cache(100000)
def best(table, sign):
    if all(v == table[0] for v in table):
        return int(table[0] == sign)
    costs = []
    for i in bits(len(table)-1):
        a, b = (tuple(v for j, v in enumerate(table) if j & i == z) for z in (0, i))
        if a != b:
            costs.append(best(a, sign) + best(b, sign))
    return min(costs)


def weights():
    for n, f in [
        (1, bool),
        (2, lambda x: x == 3),
        (2, bool),
        (3, lambda x: x == 7),
        (3, bool),
        (3, lambda x: x.bit_count() >= 2),
        (3, lambda x: (x & 1) or x >= 6),
        (3, lambda x: x & 1 and x & 6),
    ]:
        t = tuple(int(bool(f(x))) for x in range(1 << n))
        yield n, t, tuple(best(t, b) for b in (0, 1))


def compare(rows, costs, free, word, b):
    """Independent minimum over raw control trees. Returns the leaf cells too."""
    at = [word | x for x in subsets(free)]
    names = set(rows[x] for x in at)
    values = {b if name >= 2 else name for name in names}
    options = []
    if len(values) == 1:
        price = int(b in values)
        if price:
            price = max([1]+[costs[name][b] for name in names if name >= 2])
        options.append((price, (tuple(at),)))
    for i in bits(free):
        low, left = compare(rows, costs, free ^ i, word, b)
        high, right = compare(rows, costs, free ^ i, word | i, b)
        options.append((low+high, left+right))
    return min(options)


def maps():
    for labels in product(range(4), repeat=4):
        def below(i, j):
            return i == j or i == 0 or j == 1
        if all(below(labels[i], labels[i | a]) for i in range(4) for a in (1, 2)):
            yield labels


def examples():
    items = list(weights())
    for l in maps():
        for a, b in product(items, repeat=2):
            yield l, a, b


def prices(first, stop):
    stats = Counter()
    for j, (row, a, b) in enumerate(islice(examples(), first, stop), first):
        n, x, u = a
        m, y, v = b
        f = tuple((0, 1, x[(t >> 2) % len(x)], y[t >> (n+2)])[row[t & 3]]
                  for t in range(1 << (2+n+m)))
        raw = tuple(best(f, z) for z in (0, 1))
        d, e = (compare(row, (None, None, u, v), 3, 0, z) for z in (0, 1))
        demand(d[0] <= raw[0] and e[0] <= raw[1], ('direction', j))
        paid = 0
        seen = set()
        for left, right in product(d[1], e[1]):
            cell = set(left).intersection(right)
            if not cell:
                continue
            labels = {row[i] for i in cell}
            demand(len(labels) == 1 and not seen.intersection(cell), ('refinement', j))
            seen.update(cell)
            z = labels.pop()
            if z >= 2:
                pair = u if z == 2 else v
                paid += pair[0]*pair[1]
        demand(len(seen) == 4 and paid <= raw[0]*raw[1], ('price', j))
        stats.update(examples=1, all_names=int(len(set(row)) == 4),
                     equal=int(paid == raw[0]*raw[1]),
                     strict=int(d[0] < raw[0] or e[0] < raw[1]))
    return stats


def groups_from_words(t, bits_in, eligible):
    """Find exchange classes by testing every transposition on every word."""
    while eligible:
        i = eligible & -eligible
        group = i
        for j in bits(eligible ^ i):
            if all(t[x | i] == t[x | j] for x in subsets(bits_in ^ i ^ j)):
                group |= j
        yield group
        eligible ^= group


def measure(t, all_bits, group):
    m = group.bit_count()
    if m > 2:
        for x in subsets(all_bits ^ group):
            if any(t[x | i] != t[x | group ^ i] for i in bits(group)):
                return m.bit_length()
    return 1


def scalar(table, free, costs):
    """Optimize raw probes on controls without compressing any counts."""
    @lru_cache(None)
    def walk(rest, x):
        z = table[x]
        if all(z == table[x | i] for i in subsets(rest)):
            return costs[z] if z else 1
        return min(walk(rest ^ i, x) + walk(rest ^ i, x | i) for i in bits(rest))
    return walk(free, 0)


def local_checks(table):
    """All control choices, and the exact raw optimum for each chosen cover."""
    active = sum(i for i in bits(len(table)-1)
                 if any(table[x] != table[x | i] for x in range(len(table))))
    if not active:
        return 0, 1
    pair = sn.lists([[x for x in subsets(active) if table[active ^ x if b == 0 else x] == b
                      and all(table[(active ^ x if b == 0 else x) ^ i] != b
                              for i in bits(x))] for b in (0, 1)])
    width, costs = 0, {}
    for area, (children, _) in sn.hierarchy(pair, active).items():
        if not children:
            costs[area] = 2
            continue
        sel = {z & -z: z for z in children}
        slots = sum(sel)
        # Find live exteriors by scanning the target table.
        base = next(x for x in subsets(active ^ area) if table[x] != table[x | area])
        g = {y: table[base | sum(sel[i] for i in bits(y))] for y in subsets(slots)}

        def works(c):
            free = slots ^ c
            for x in subsets(c):
                if sum(any(g[x | t] != g[x | t | i] for t in subsets(free ^ i))
                       for i in bits(free)) > 1:
                    return False
            return True

        singles = sum(i for i in sel if sel[i] == i)
        units = {a: measure(g, slots, a) for a in groups_from_words(g, slots, singles)}
        for i in bits(slots ^ singles):
            z = sel[i]
            u = next(x for x in subsets(active ^ z) if table[x] != table[x | z])
            t = {x: table[u | x] for x in subsets(z)}
            units[i] = sum(measure(t, z, part) for part in groups_from_words(t, z, z))
        options = {c: sum(w for u, w in units.items() if u & c)
                   for c in subsets(slots)
                   if all(not u & c or not u & ~c for u in units) and works(c)}
        cost = min(options.values())
        width = max(width, cost)
        cover, actual = se.controls(sn.inside(pair, area), children)
        chosen = sum(b.mask for b in cover)
        demand(options[chosen & slots] == actual == cost, 'minimum cover')
        cells = {}
        for x in subsets(chosen):
            low, high = base | x, base | x | (area ^ chosen)
            if table[low] == table[high]:
                cells[x] = 0 if table[low] else -1
            else:
                cells[x] = next(p for p in children if not p & chosen and table[low | p])
        costs[area] = scalar(cells, chosen, {**costs, -1: 1})
    return width, costs[active]


def fit(table, optimum, cutoff=Fraction(1, 3)):
    n = len(table).bit_length()-1
    seen = set()
    info = {}

    def ask(x):
        demand(0 <= x < len(table) and x not in seen, 'membership')
        seen.add(x)
        return table[x]

    tree = se.learn(n, optimum, cutoff, ask, info)
    count, depth = summary(tree)
    demand((count, depth) == (info['leaves'], info['depth']), 'occurrences')
    demand(count >= optimum and info['queries'] == len(seen), 'cost')
    demand(all(predict(tree, x) == v for x, v in enumerate(table)), 'truth')
    return info


def census(n, first, stop):
    stats = Counter(n=n)
    for j, raw in enumerate(islice(functions(n), first, stop), first):
        t = tuple((raw >> i) & 1 for i in range(1 << n))
        size = minimum(t)[0]
        try:
            info = fit(t, size)
            demand(local_checks(t) == (info['width'], info['leaves']), 'control DP')
            demand(info['discovery'] <= 2*info['width'], 'partial cover')
        except Exception as exc:
            raise ValueError(n, j, hex(raw)) from exc
        stats.update(tables=1, predictions=len(t), optimal=int(size == info['leaves']),
                     queries=info['queries'], leaves=info['leaves'], states=info['states'],
                     gaps=info['gaps'], swaps=info['new_swaps'], macros=info['chain_tests'])
        stats['max_discovery'] = max(stats['max_discovery'], info['discovery'])
        stats['max_width'] = max(stats['max_width'], info['width'])
        stats['max_names'] = max(stats['max_names'], info['max_names'])
    return stats


def nests():
    out = []
    for m, depth in [(2, 2), (2, 3), (4, 2), (2, 5)]:
        n = (m+3)*depth + 1
        size = 2+depth*(3+(1 << (m+1)))
        info = {}
        mask = (1 << n)-1

        def f(x):
            # Hide the positions by reversing the complete input.
            return evaluate(m, depth, int(format(x, f'0{n}b')[::-1], 2))

        tree = se.learn(n, size, Fraction(1, 1 << n), f, info)
        ends = 0
        for fixed, ones, label in leaves(tree):
            demand(f(ones) == label == f(ones | (mask ^ fixed)), 'extreme verification')
            ends += 1
        demand(ends == info['leaves'], 'count')
        out.append(dict(n=n, m=m, levels=depth, size=size, verified=1 << n, **info))
    return out


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('mode', choices=('prices', 'census', 'nests'))
    p.add_argument('--n', type=int, default=5)
    p.add_argument('--start', type=int, default=0)
    p.add_argument('--stop', type=int)
    a = p.parse_args()
    if a.mode == 'prices':
        result = prices(a.start, a.stop)
    elif a.mode == 'census':
        result = census(a.n, a.start, a.stop)
    else:
        result = nests()
    print(dumps(result, sort_keys=True))
