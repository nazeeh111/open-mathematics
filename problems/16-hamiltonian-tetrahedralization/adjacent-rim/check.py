#!/usr/bin/env python3
"""Exact tests for Adjacent end faces in a cone. Python 3.10+, no packages."""

from collections import Counter
from functools import lru_cache
from itertools import combinations
from fractions import Fraction


def key(s):
    return ''.join(sorted(s))


def sides(chain):
    return [a + b for a, b in zip(chain, chain[1:])]


def signed(x):
    return (x > 0) - (x < 0)


def subsets(s, size):
    return map(''.join, combinations(s, size))


def bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


COMMON = dict(v=(0, 0, 225), u=(0, 40, 225), y=(20, 20, 1), z=(60, 20, 1),
              a=(-100, -60, 1320), b=(-465, -295, 5327),
              c=(-345, -215, 4009), d=(-1810, -1150, 20096),
              i=(-4000, -3000, 10000002), j=(4000, -3001, 10000003),
              k=(-1, 4000, 10000005))
RIGHT = {8: dict(e=(120, 26, 91), f=(66, 22, 25)),
         10: dict(e=(120, 24, 158), f=(-540, 556, 7526),
                  g=(-47, 85, 860), h=(-79, 104, 1110))}


def example(m):
    """Check the homogeneous data, the stacking face and planar tests."""
    rows = COMMON | RIGHT[m]
    a = 'vabcdu'
    b = 'vefu' if m == 8 else 'vefghu'
    rim = a + b[-2:0:-1]
    far = ['y' + e for e in sides(a)] + ['z' + e for e in sides(b)] + ['vyz', 'uyz']
    assert len(far) == m + 2 and len(rim) == m

    @lru_cache(None)
    def area(tr):
        (x, y, _), (u, v, _), (w, t, _) = map(rows.get, tr)
        return (u - x) * (t - y) - (v - y) * (w - x)

    def det(cell):
        # Rows (X,Y,1,w), with (0,0,0,1) at p.
        return sum((-1)**(3-i) * (1 if c == 'p' else rows[c][2])
                   * area(cell[:i] + cell[i+1:])
                   for i, c in enumerate(cell)
                   if c == 'p' or 'p' not in cell)

    vertices = key(''.join(rows))
    flat = {t for t in subsets(key(vertices + 'p'), 4) if det(t) == 0}
    assert flat == ({key('pvzf')} if m == 8 else set())
    low, high = set(), set()
    for t in subsets(vertices, 3):
        products = [area(t) * det(t + l) for l in vertices if l not in t]
        if min(products) > 0:
            low.add(t)
        if max(products) < 0:
            high.add(t)
    assert len(low) == 2*m + 5 and high == {'ijk'} and set(map(key, far)) <= low
    assert set(''.join(low)) == set(rows)
    assert all(area(side + l) > 0 for side in sides('ijki')
               for l in vertices if l not in 'ijk')
    assert all(area('y' + e) < 0 for e in sides(a + 'zv'))
    assert all(area('z' + e) > 0 for e in sides(b + 'yv'))

    def triangulations(polygon):
        if len(polygon) == 2:
            yield set()
        for i in range(1, len(polygon) - 1):
            t = polygon[0] + polygon[i] + polygon[-1]
            if area(t) > 0:
                for u in triangulations(polygon[:i+1]):
                    for v in triangulations(polygon[i:]):
                        yield u | v | {key(t)}

    assert list(triangulations(a[::-1])) == [set(map(key, 'vau acu abc cdu'.split()))]
    for x, t in [('au', 'v'), ('ac', 'u'), ('cu', 'a')]:
        assert area(x + 'y') * area(x + t) > 0
    right = 'vef vfy fuy' if m == 8 else 'vey euy egu efg ghu'
    assert list(triangulations(b + 'y')) == [set(map(key, right.split()))]
    if m == 8:
        assert area('vzf') == 0 and rows['v'][0] < rows['z'][0] < rows['f'][0]
    else:
        assert all(area(x + 'z') > 0 for x in sides('veyv'))
    for l in 'abcd':
        for r in 'z' + b[1:-1]:
            assert (area(l+r+'v') * area(l+r+'u') > 0 or
                    area('vu'+l) * area('vu'+r) > 0)
    print(f'rim {m}: lower facets {len(low)}, upper {sorted(high)}, flat {sorted(flat)}')
    # Control the optional expansion of the entire exterior triangulation.
    assert {t for t in low if 'b' in t} == set(map(key, 'ybc bcd bdv vba yba'.split()))

    def residual(t, l):
        return Fraction(det(t + l), area(t))

    assert [residual('bdv', x) for x in 'cy'] == [Fraction(99, 4), Fraction(179, 4)]
    assert [residual('vba', x) for x in 'cy'] == [Fraction(9, 8), Fraction(1, 8)]
    after = (low - set(map(key, 'ybc bcd bdv'.split()))) | {
        key('q' + side) for side in sides('ycdvby')
    }
    for disk in (low, after):
        assert set(passages(['p' + t for t in sorted(disk)], 'ijk')) == set('ijk')
        print(f'  exterior: {len(disk)} triangles, all three openings')
    return key('pyz' + rim), rim, [key('p'+t) for t in far], det

def fillings(vertices, initial, det):
    """Enumerate compatible signed-face completions of the fixed boundary."""
    signs = {t: signed(det(t)) for t in subsets(vertices, 4)}
    cells = [t for t in signs if signs[t]]
    number = {t: i for i, t in enumerate(cells)}
    triangles = {t: i for i, t in enumerate(subsets(vertices, 3))}

    # The two signs of a face are consecutive slots, interchanged by XOR 1.
    slots = []
    owners = [0] * (2 * len(triangles))
    for i, t in enumerate(cells):
        four = [2 * triangles[t[:j] + t[j+1:]] + (signs[t] * (-1)**j > 0)
                for j in range(4)]
        slots.append(four)
        for slot in four:
            owners[slot] |= 1 << i
    conflicts = [0] * len(cells)
    for i, four in enumerate(slots):
        for slot in four:
            conflicts[i] |= owners[slot]

    # Cell pairs are incompatible if they contain opposite circuit supports.
    containing = Counter()
    for i, cell in enumerate(cells):
        for k in range(1, 5):
            for x in subsets(cell, k):
                containing[x] |= 1 << i
    for w in subsets(vertices, 5):
        minors = [(-1)**i * signs[w[:i]+w[i+1:]] for i in range(5)]
        pos = ''.join(c for c, a in zip(w, minors) if a > 0)
        neg = ''.join(c for c, a in zip(w, minors) if a < 0)
        assert pos and neg  # Here every five labels have affine rank four.
        for a, b in ((pos, neg), (neg, pos)):
            for i in bits(containing[a]):
                conflicts[i] |= containing[b]

    boundary = set()
    for t in initial:
        for s in slots[number[t]]:
            if s ^ 1 in boundary:
                boundary.remove(s ^ 1)
            else:
                assert s not in boundary
                boundary.add(s)
    allowed = (1 << len(cells)) - 1
    for s in boundary:
        allowed &= ~owners[s ^ 1]

    def search(chosen, pending, free):
        if not pending:
            yield chosen
            return
        options = min((owners[s] & free for s in pending), key=int.bit_count)
        for i in bits(options):
            needed = pending.copy()
            for s in slots[i]:
                if s in needed:
                    needed.remove(s)
                else:
                    needed.add(s ^ 1)
            yield from search(chosen + [cells[i]], needed, free & ~conflicts[i])

    yield from search([], boundary, allowed)


def passages(cells, rim):
    """Try all simple paths between each pair of consecutive port owners."""
    graph = [0] * len(cells)
    for i, j in combinations(range(len(cells)), 2):
        if len(set(cells[i]) & set(cells[j])) == 3:
            graph[i] |= 1 << j
            graph[j] |= 1 << i

    def owner(side):
        (i,) = [i for i, t in enumerate(cells) if set('p' + side) <= set(t)]
        return i

    @lru_cache(None)
    def path(i, end, available):
        if i == end:
            return not available
        return any(path(j, end, available ^ (1 << j)) for j in bits(graph[i] & available))

    owners = list(map(owner, sides(rim + rim[0])))
    for i, label in enumerate(rim):
        a, b = owners[i-1], owners[i]
        if path(a, b, ((1 << len(cells)) - 1) ^ (1 << a)):
            yield label


def verify_example(m):
    vertices, rim, initial, det = example(m)
    sizes, good = Counter(), Counter()
    for cells in fillings(vertices, initial, det):
        sizes[len(cells)] += 1
        good.update(passages(cells, rim))
    histogram = ([1, 4, 5, 5, 4, 2] if m == 8 else
                 [1, 4, 6, 8, 11, 9, 6, 3, 1])
    assert sizes == dict(enumerate(histogram, m+2))
    assert set(good) == set(rim) - {'v'}
    print(f'  cells: {dict(sorted(sizes.items()))}, total {sum(sizes.values())}')
    print('  fillings serving each consecutive pair:', {i: good[i] for i in rim})

ROWS = [
    'pafv afvy abfy pabf pbfu bfuy fuyz fvyz efvz pefv',
    'pabv abvy bfvy pbfv pbfu bfuy fuyz fvyz efvz pefv',
    'pabv abvy buvy pbuv pfuv fuvy fuyz fvyz efvz pefv',
]
EXCEPTION = [
    'pafv pabf pbfu pfuq zfuq fuyz bfuy abfy afvy fvyz efvz pefv',
    'pabv abvy bvyz buyz bfuz zfuq pfuq pbfu pbfv bfvz efvz pefv',
    'pabv abvy buvy pbuv pfuv pfuq zfuq fuyz fuvy fvyz efvz pefv',
]


def boundary(cells):
    count = Counter(s for t in cells for s in subsets(key(t), 3))
    assert all(1 <= n <= 2 for n in count.values())
    return {s for s in count if count[s] == 1}


def verify_rows():
    for i in range(3):
        for side in ['', 'ab', 'bu', 'ef', 'fu']:
            a, b = 'vabu', 'vefu'
            if side:
                arm = 'y' if side in a else 'z'
                ear = side[0] + 'q' + side[1]
                a = a.replace(side, ear)
                b = b.replace(side, ear)
            initial = (['py' + e for e in sides(a)] + ['pz' + e for e in sides(b)]
                       + ['pvyz', 'puyz'])
            detached = []
            if side:
                detached.extend(['p' + ear, arm + ear])
            if i in (1, 2):
                detached.extend(['pabv', 'yabv'])
            if i == 1 and side == 'fu':
                detached.extend(['ybvz', 'ybuz'])
            if i == 2:
                detached.extend(['pbuv', 'ybuv'])
            remaining = boundary(initial) ^ boundary(detached)
            mesh = detached + ['f' + t for t in remaining if 'f' not in t]
            assert boundary(mesh) == boundary(initial)

            order = (EXCEPTION if side == 'fu' else ROWS)[i].split()
            if side and side != 'fu':
                u, v = [next(j for j, cell in enumerate(order)
                             if set(x + side) <= set(cell)) for x in ('p', arm)]
                assert abs(u-v) == 1
                extra = ['p' + ear, arm + ear]
                order[max(u, v):max(u, v)] = extra if u < v else extra[::-1]
            assert sorted(map(key, order)) == sorted(map(key, mesh))
            assert set('pva') <= set(order[0]) and set('pve') <= set(order[-1])
            assert all(len(set(t) & set(u)) == 3 for t, u in zip(order, order[1:]))
    print('15 positive lists: exact boundary, coning and traversal incidences verified')


def verify_convex_example():
    """An exact nonsimplicial instance of the two odd ladders, r=s=5."""
    a, b = 'vabcdu', 'veghfu'
    rows = dict(v=(0, 10, 100), u=(0, 0, 100), y=(2, 8, 1), z=(5, 8, 1))
    for chain, sign in ((a, -1), (b, 1)):
        for i, c in enumerate(chain[1:-1]):
            rows[c] = (sign * 3*(4-i), 2*(4-i), 100-i*(4-i))

    def det(t):
        vec = [(0, 0, 0, 1) if c == 'p' else
               (rows[c][0], rows[c][1], 1, rows[c][2]) for c in t]

        def determinant(matrix):
            if len(matrix) == 1:
                return matrix[0][0]
            return sum((-1)**i * x * determinant([r[:i]+r[i+1:] for r in matrix[1:]])
                       for i, x in enumerate(matrix[0]) if x)
        return determinant(vec)

    far = ['y'+e for e in sides(a)] + ['z'+e for e in sides(b)] + ['vyz', 'uyz']
    for t in far:
        assert all(det(t+'p') * det(t+c) > 0 for c in rows if c not in t)
    assert all(det('p'+s+t+c) == 0 for s, t in ('au', 'eu')
               for c in (a[1:] if s == 'a' else b[1:]))
    assert all(det('p'+t) == 0 for t in subsets('ayze', 3))

    order = []
    for i, e in enumerate(sides(a)):
        order.extend([pole + 'f' + e for pole in ('py' if i % 2 == 0 else 'yp')])
    order.extend(['fuyz', 'fvyz'])
    for i, e in enumerate(reversed(sides(b[1:-1]))):
        order.extend([pole + 'v' + e for pole in ('zp' if i % 2 == 0 else 'pz')])

    def signs(cells):
        slots = Counter()
        for t in map(key, cells):
            direction = signed(det(t))
            assert direction
            for i in range(4):
                slots[t[:i] + t[i+1:]] += (-1)**i * direction
        return {t: z for t, z in slots.items() if z}

    assert len(order) == 18 and len(set(map(key, order))) == 18
    assert signs(order) == signs(['p'+t for t in far])
    assert set('pva') <= set(order[0]) and set('pve') <= set(order[-1])
    assert all(len(set(t) & set(v)) == 3 for t, v in zip(order, order[1:]))
    print('convex projection: two six-sided facets, 18-cell traversal verified')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable Python assertions to run the verifier.')
    verify_rows()
    verify_convex_example()
    for m in (8, 10):
        verify_example(m)
