"""Optional exhaustive stress test of the expansion and both seams.

Enumerate feasible unsigned strip permutations, assign the induced
directions and put all compatible nonempty tests into one map. A second
map per order has no tests. The physical replay derives the MV word from
the proposed ranks and computes side partners directly from coordinates.
"""

import argparse
from itertools import permutations, product

from reduce_map import Map, Strip


def noncrossing(order):
    pos = {v: j for j, v in enumerate(order)}
    for i in range(len(order)-1):
        a, b = sorted((pos[i], pos[i+1]))
        for j in range(i+2, len(order)-1, 2):
            if (a < pos[j] < b) != (a < pos[j+1] < b):
                return False
    return True


def compatible(order):
    for labels in product('XYZ', repeat=len(order)):
        test = ''.join(labels).replace('Z', '')
        if 'X' in test and 'Y' in test and 'YX' not in test:
            yield tuple({v for v, name in zip(order, labels) if name == a} for a in 'XY')


def physical(labels, word, n):
    rank = [-1] * (3*n)
    assert len(labels) == 5*n-3 and len(word) == 3*n
    for j, v in enumerate(word):
        assert 0 <= v < 3*n and rank[v] == -1
        rank[v] = j
    bits = iter(labels)
    for v in range(3*n):
        r, c = divmod(v, n)
        for u in ([v+1] if c+1 < n else []) + ([v+n] if r < 2 else []):
            above = u if rank[u] > rank[v] else v
            a, b = divmod(above, n)
            assert next(bits) == ('1' if a%2 == b%2 else '0')
    pending = [[], [], [], []]
    for v in word:
        r, c = divmod(v, n)
        h = -1 if c%2 else 1
        t = -n if r%2 else n
        for page, u in enumerate((v+h, v-h, v+t, v-t)):
            if not 0 <= u < 3*n or (page < 2 and u//n != r):
                continue
            if rank[u] > rank[v]:
                pending[page].append(u)
            else:
                assert pending[page].pop() == v
    assert not any(pending)
    return rank


def read_guards(order, tests, n, rank):
    cells = {}
    start = 0
    for i in range(len(order)):
        # Four guards plus one guard pair for each test. The reference
        # coordinates below make no call to the compiler's index helpers.
        slots = [7, 7, 7]
        for x, y in tests:
            slots.extend([14 if i in x or i in y else 16, 7, 7])
        slots.append(7)
        width = sum(slots)
        offset = 0
        for j, size in enumerate(slots):
            if size == 7 and 0 < j < len(slots)-1:
                for r, c in product(range(3), range(7)):
                    col = offset+c
                    v = r*n + start + (width-1-col if i%2 else col)
                    key = j, r, c, col%2
                    cells.setdefault(key, []).append((rank[v], i))
            offset += size
        start += width
    assert start == n
    for (_, r, _, parity), group in cells.items():
        assert tuple(i for _, i in sorted(group)) == order[::(-1)**(r+parity)]


def run(n):
    orders = maps = tests = columns = 0
    for word in permutations(range(n)):
        if not noncrossing(word):
            continue
        orders += 1
        forward = tuple(word.index(i) < word.index(i+1) for i in range(n-1))
        all_tests = tuple(compatible(word))
        for t in ([(), all_tests] if all_tests else [()]):
            grid = Map(Strip(forward, t))
            rank = physical(grid.labels(), grid.lift(word), grid.n)
            read_guards(word, t, grid.n, rank)
            maps += 1
            tests += len(t)
            columns += grid.n
    print(n, 'stamps', orders, 'orders', maps, 'maps', tests, 'tests', columns, 'columns', flush=True)
    return orders, maps, tests


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification needs assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, choices=range(1, 7), default=6)
    limit = parser.parse_args().through
    totals = tuple(map(sum, zip(*(run(n) for n in range(1, limit+1)))))
    print('Totals', totals)
    if limit == 6:
        assert totals == (219, 437, 21330)
