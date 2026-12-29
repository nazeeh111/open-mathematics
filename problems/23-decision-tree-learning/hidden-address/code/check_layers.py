"""Check the middle-layer construction. The asymptotic proof is in Section 7."""

import json
from collections import Counter, defaultdict
from math import comb, isqrt
from itertools import product


def live(side, residue):
    if residue == 4:
        return 'A'
    if residue in ((1, 6), (2, 7))[side]:
        return 'B'
    return None


def check_edges():
    edges = []
    for t in range(8):
        lower = live(0, t)
        assert lower == live(1, -t % 8)
        for block in 'AB':
            u = (t + (block == 'A')) % 8
            upper = live(1, u)
            if lower and upper:
                assert lower == upper != block
                edges.append((block, t, u))
    assert edges == [('A', 1, 2), ('B', 4, 4), ('A', 6, 7)]
    for i, x, y in product(range(2), repeat=3):
        assert (x | y if i else x & y) == (x + y + i >= 2)
    return edges


def choose(q, count):
    """Color each layer cyclically and use the same color on complements."""
    result = {}
    for block, size in zip('AB', (2*q, 2*q+1)):
        seen = Counter()
        for x in range(1 << size):
            j = x.bit_count()
            if 2*j >= size:
                continue
            u = seen[j] % count
            seen[j] += 1
            result[block, x] = result[block, x ^ ((1 << size) - 1)] = u
    return result


def check_words(q):
    m = 1 << q
    n = 4*q+1
    pairs = choose(q, m//2)
    mask = (1 << (2*q)) - 1
    full = (1 << n) - 1

    def gate(x):
        side = x.bit_count() - 2*q
        if side in (0, 1):
            a = x & mask
            which = live(side, (a.bit_count()-q) % 8)
            if which:
                return side, pairs[which, a if which == 'A' else x >> (2*q)]
        return int(side > 0), None

    # Counts below are over address words and do not enumerate the m data bits.
    layers = defaultdict(Counter)
    for (block, x), color in pairs.items():
        layers[block, x.bit_count()][color] += 1
    for (block, j), counts in layers.items():
        size = 2*q + (block == 'B')
        assert sum(counts.values()) == comb(size, j)
        lo, hi = divmod(comb(size, j), m//2)
        assert sorted(counts[i] for i in range(m//2)) == (
            [lo]*(m//2-hi) + [lo+1]*hi)
    active = switched = 0
    for x in range(1 << n):
        side, color = gate(x)
        assert gate(x ^ full) == (1-side, color)
        if color is None:
            continue
        active += 1
        if side == 0:
            for i in range(n):
                if not x & (1 << i):
                    top, other = gate(x | (1 << i))
                    assert top == 1 and other in (None, color)
                    switched += other is not None
    return dict(m=m, addresses=1 << n, live=active, majority_edges=switched)


def check_counts(q):
    """Count the two sets of words used for one specified direction each."""
    m = 1 << q
    counts = {}
    for block, r in [('A', 1), ('B', 4)]:
        total = 0
        for t in range(r, isqrt(q)+1, 8):
            off = live(0, t % 8)
            assert off != block and off == live(1, (t+(block == 'A')) % 8)
            a, b = comb(2*q-(block == 'A'), q+t), comb(2*q+(block == 'A'), q-t)
            selected = b if block == 'A' else a
            assert selected >= m
            assert (m//4) * (selected // (m//2)) * 4 >= selected
            total += a*b
        assert total > 0
        counts[block] = total
    return dict(q=q, settings=1 << (4*q), directions=counts)


if __name__ == '__main__':
    print(json.dumps(dict(edges=check_edges(), words=[check_words(q) for q in (2, 3, 4)],
                          counts=[check_counts(q) for q in (16, 64, 144)]),
                     indent=2, sort_keys=True))
