"""Independent finite checks for flow.tex. Standard library, Python 3.10+."""
if not __debug__:
    raise RuntimeError("These tests require assertions enabled.")
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations, product


@lru_cache(None)
def weights(m):
    # Bit w of each column is the corresponding edge's weight under w.
    width = 1 << m
    cols = []
    for i in range(m):
        h = 1 << i
        block = ((1 << h) - 1) << h
        stride = 2 * h
        while stride < width:
            block |= block << stride
            stride *= 2
        cols.append(block)
    return (1 << width) - 1, cols


def odd(edges, cols):
    ans = 0
    while edges:
        e = edges & -edges
        ans ^= cols[e.bit_length() - 1]
        edges ^= e
    return ans


@lru_cache(None)
def patterns(start, n):
    return [tuple(tuple(sorted(uv)) for uv in zip(p, p[1:] + p[:1]))
            for j in range(3, n - start + 1)
            for p in permutations(range(start, n), j)
            if p[0] == min(p) and p[1] < p[-1]]


def cycles(n, g, start=0):
    labels = {uv: [] for uv in combinations(range(start, n), 2)}
    for i, uv in enumerate(g):
        if uv in labels:
            labels[uv].append(1 << i)
    for copies in labels.values():
        for x, y in combinations(copies, 2):
            yield x | y
    for route in patterns(start, n):
        for choice in product(*(labels[uv] for uv in route)):
            yield sum(choice)


def cut(g, b):
    return sum(1 << i for i, (x, y) in enumerate(g)
               if ((b >> x) ^ (b >> y)) & 1)


def parity_pairs(n, g, admissible, cols):
    # Enumerate simple paths directly, ignoring any cactus structure.
    adj = [[] for i in range(n)]
    for i, (x, y) in enumerate(g):
        adj[x].append((y, 1 << i))
        adj[y].append((x, 1 << i))
    count = 0
    for a in range(n):
        paths = [[] for i in range(n)]
        def extend(x, seen, edges):
            if x > a:
                paths[x].append(edges)
            for y, e in adj[x]:
                if not (seen >> y) & 1:
                    extend(y, seen | (1 << y), edges | e)
        extend(a, 1 << a, 0)
        for ps in paths:
            if ps:
                count += 1
                possible = [0, 0]
                for p in ps:
                    if any(p & q == 0 for q in ps):
                        w = odd(p, cols)
                        possible[0] |= admissible & ~w
                        possible[1] |= admissible & w
                assert possible == [admissible] * 2, (g, a, ps)
    return count * admissible.bit_count()


def theorem(n, bound):
    stats = Counter()
    pairs = list(combinations(range(n), 2))
    for mult in product(range(bound + 1), repeat=len(pairs)):
        parity = 0
        for m, (x, y) in zip(mult, pairs):
            if m % 2:
                parity ^= (1 << x) | (1 << y)
        if parity:
            continue
        g = [uv for uv, k in zip(pairs, mult) for i in range(k)]
        cuts = [cut(g, b) for b in range(1, 1 << n, 4)]
        k = min(c.bit_count() for c in cuts)
        full, cols = weights(len(g))
        cs = list(cycles(n, g))
        unbalanced = full
        for z in cs:
            unbalanced &= odd(z, cols)
            if not unbalanced:
                break
        if unbalanced:
            stats['parity_pair_weight_cases'] += parity_pairs(n, g, unbalanced, cols)
        if not k:
            continue
        stats['graphs'] += 1
        stats['weighted'] += 1 << len(g)
        stats['max_k'] = max(k, stats['max_k'])
        M = 0
        for c in cuts:
            if c.bit_count() == k:
                M |= c
        supported = min((c & M).bit_count() for c in cuts) == k
        stats['M_insufficient'] += int(not supported)
        no_deletion = no_balanced_off_M = full
        for z in cs:
            survives = all((c & ~z).bit_count() >= k for c in cuts)
            if survives:
                no_deletion &= odd(z, cols)
            if z & M == 0:
                no_balanced_off_M &= odd(z, cols)
        assert no_deletion == (no_balanced_off_M if supported else 0), (g, k, M)
        stats['no_deletion_weighted'] += no_deletion.bit_count()
    print('theorem', n, bound, dict(stats), flush=True)


def regular(n, i=0, needed=None, g=()):
    if needed is None:
        needed = [4] * n
    if i == n:
        yield g
        return
    for neighbors in combinations([j for j in range(i + 1, n) if needed[j]], needed[i]):
        rem = needed.copy()
        for j in neighbors:
            rem[j] -= 1
        if all(rem[j] <= n - i - 2 for j in range(i + 1, n)):
            yield from regular(n, i + 1, rem, g + tuple((i, j) for j in neighbors))


def atoms(n):
    stats = Counter()
    for g in regular(n):
        stats['quartic'] += 1
        if any(cut(g, b).bit_count() < 6 for b in range(1, 1 << n, 2)
               if 2 <= b.bit_count() <= n - 2):
            continue
        stats['atoms'] += 1
        adjacent = (0, 1) in g
        cuts = [cut(g, b) for b in range(1, 1 << n, 4)]
        full, cols = weights(len(g))
        bad = full
        for z in cycles(n, g, start=2):
            if all((c & ~z).bit_count() >= 4 for c in cuts):
                bad &= odd(z, cols)
                if not bad:
                    break
        if n >= 6 and (adjacent or n >= 8):
            assert not bad, g
            stats['eligible'] += 1
            stats['eligible_weighted'] += 1 << len(g)
        elif bad:
            stats['excluded_graphs_with_failures'] += 1
            stats['excluded_failing_weights'] += bad.bit_count()
    print('atoms', n, dict(stats), flush=True)


if __name__ == '__main__':
    for n, bound in [(2, 12), (3, 6), (4, 3), (5, 2)]:
        theorem(n, bound)
    for n in range(5, 9):
        atoms(n)
