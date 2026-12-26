"""Reconstruct every physical history behind the remaining truth masks.

The first two rows are fixed.  In a partial row, -1 means no decision,
i at i means a required idle, and j at i requires the edge {i,j}.
A history may include both outputs of a gate without using two gates.
"""
from collections import defaultdict
from itertools import product
from openings import check


def indices(bits):
    while bits:
        yield (bits & -bits).bit_length() - 1
        bits &= bits - 1


def play(word, row):
    for i, j in enumerate(row):
        if i < j and word >> i & 1 and not word >> j & 1:
            word ^= (1 << i) | (1 << j)
    return word


def gate(n, i, j):
    row = [-1] * n
    row[i], row[j] = j, i
    return tuple(row)


def union(left, right):
    if any(a >= 0 and b >= 0 and a != b for a, b in zip(left, right)):
        return None
    return tuple(map(max, left, right))


def compose(p, q, upper):
    # Compose two signals with disjoint or agreeing histories.
    i, *first = p
    j, *other = q
    if i == j:
        return None
    rows = []
    for a, b in zip(first, other, strict=True):
        result = union(a, b)
        if result is None:
            return None
        rows.append(result)
    return ((max if upper else min)(i, j), *rows, gate(len(rows[0]), i, j))


def column(words, i):
    return sum(((x >> i) & 1) << j for j, x in enumerate(words))


class Opening:
    def __init__(self, n, key):
        self.n = n
        self.base = [tuple(ord(c)-65 for c in key[j:j+n]) for j in (0, n)]
        first, second = self.base
        for row in self.base:
            check(all(0 <= j < n and row[j] == i for i, j in enumerate(row)), "row")
        # Independently simulate the two rows on the entire cube.
        self.words = sorted({play(play(x, first), second) for x in range(1 << n)})
        self.x = [column(self.words, i) for i in range(n)]
        self.level = [sum(1 << j for j, x in enumerate(self.words) if x.bit_count() == k)
                      for k in range(n+1)]
        self.low = [x for x in self.words if x.bit_count() == 5]
        self.high = [x for x in self.words if x.bit_count() == n-5]

    def fourth(self):
        # Keep full decisions, including idles and inactive comparisons.
        # Use ordinary truth bits on both levels, then complement the high bits.
        n = self.n
        bits = [column(self.low + self.high, i) for i in range(n)]
        cut = (1 << len(self.low)) - 1
        high = (1 << len(self.high)) - 1
        options = defaultdict(set)

        def add(mask, index, third, fourth):
            a = high ^ (mask >> len(self.low))
            b = mask & cut
            options[a, b].add((index, third, fourth))

        choices = []
        for i, x in enumerate(bits):
            row = []
            for j, y in enumerate(bits):
                result = x & y if i < j else x | y
                row.append((result, gate(n, i, j)))
            choices.append(row)
        for i in range(n):
            for x, r in choices[i]:
                add(x, i, r, gate(n, i, i))
            for j in range(i+1, n):
                comparison = gate(n, i, j)
                for (x, a), (y, b) in product(choices[i], choices[j]):
                    joint = union(a, b)
                    if joint is not None:
                        add(x & y, i, joint, comparison)
                        add(x | y, j, joint, comparison)
        return options


def decompositions(columns, masks):
    """Find x,y with A_x and A_y disjoint and B_x | B_y = mask.

    Each bit of 'pool' denotes a complete column (not an input word).
    The index records which columns have a given bit of A or B set.
    """
    for_a = defaultdict(int)
    for_b = defaultdict(int)
    for i, (a, b) in enumerate(columns):
        for k in indices(a):
            for_a[k] |= 1 << i
        for k in indices(b):
            for_b[k] |= 1 << i

    for mask in masks:
        pool = (1 << len(columns))-1
        for k, table in for_b.items():
            if not (mask >> k & 1):
                pool &= ~table
        while pool:
            i = (pool & -pool).bit_length()-1
            pool &= pool-1
            a, b = columns[i]
            if 2*a.bit_count() > len(for_a):
                # The remaining columns have at least as many misses as i.
                break
            partners = pool
            for k in indices(mask ^ b):
                partners &= for_b[k]
                if not partners:
                    break
            if not partners:
                continue
            for k in indices(a):
                partners &= ~for_a[k]
                if not partners:
                    break
            for j in indices(partners):
                c, d = columns[j]
                check(not a & c and b | d == mask, "factorization")
                yield mask, columns[i], columns[j]


def histories(opening, pairs):
    available = opening.fourth()
    # Products involving ready columns have already been excluded.
    columns = sorted((v for v in available if v[0]), key=lambda v: v[0].bit_count())
    masks = {x for edge in pairs for x in edge}
    arms = defaultdict(set)
    factors = 0
    for mask, u, v in decompositions(columns, masks):
        factors += 1
        for p, q in product(available[u], available[v]):
            r = compose(p, q, True)
            if r is not None:
                arms[mask].add(r)
    result = set()
    for u, v in pairs:
        for p, q in product(arms[u], arms[v]):
            r = compose(p, q, False)
            if r is not None:
                result.add(r)
    return (len(masks), factors, sum(map(len, arms.values()))), sorted(result)


def record(signal):
    out, *rows = signal
    return f"{out+1} " + "".join("-" if j < 0 else chr(65+j) for row in rows for j in row)


def read_census(text, spec):
    rows = iter(text.splitlines())
    for tag, n, _, key in spec:
        summary = next(rows).split()
        check(summary[:2] == ["row", tag] and len(summary) == 8, f"row {tag}")
        high, low, fourth, ready, small, size = map(int, summary[2:])
        check(min(high, low, fourth, ready) > 0 and min(small, size) >= 0, "counts")
        pairs = set()
        for _ in range(size):
            kind, a, b = next(rows).split()
            check(kind == "pair" and len(a) == len(b) == low, "mask length")
            check(set(a+b) <= set("01"), "mask alphabet")
            x, y = sorted((int(a, 2), int(b, 2)))
            check(not (x & y), "intersecting masks")
            pairs.add((x,y))
        check(len(pairs) == size, "duplicate pair")
        if pairs:
            start = Opening(n, key)
            check(low == len(start.low) and high == len(start.high), "test levels")
            yield tag, start, sorted(pairs)
    check(next(rows, None) is None, "trailing data")
