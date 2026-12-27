"""Two tests of the proposed reduction to visits between leaf children.

Read the order from bottom to top. A positive entry j means the top cell in
column j-1, a negative one the bottom cell. All step numbers are zero based.
The large order is obtained by an explicit insertion in the smaller one.
"""

import sys
from hashlib import sha256
from itertools import pairwise
from json import dumps

from cancellation import check_weave, restriction, substitute
from chain_example import visit_tests, wind
from excursions import children
from flat import fold
from shortcuts import Path

ORDER = [
    -5, -4, -1, -7, -70, -37, -34, 34, 109, -109, -106, -103, -112, 112, 31, -31,
    -40, -67, -10, 10, 133, -133, -76, -79, -82, 82, 61, 46, 97, 94, 49, 58,
    85, -85, -130, 130, 13, -13, -58, -49, -22, 22, 121, -121, -94, -97, -118, 118,
    25, -25, -46, -61, -64, -43, -28, 28, 115, -115, -100, -91, -124, 124, 19, -19,
    -52, -55, -16, 16, 127, -127, -88, 88, 55, 52, 91, 100, 43, 64, 79, 76,
    67, 40, 103, 106, 37, 70, 73, -73, -136, 136, 7, -144, 144, 1, 4, 141,
    -141, -140, 140, 5, 6, 139, -139, -142, 142, 3, 2, 143, -143, 8, 135, -135,
    -74, 74, 69, 38, 105, 104, 39, 68, 75, 80, 63, 44, 99, 92, 51, 56,
    87, -87, -128, 128, 15, -15, -56, -51, -20, 20, 123, -123, -92, -99, -116, 116,
    27, -27, -44, -63, -62, -45, -26, 26, 117, -117, -98, -93, -122, 122, 21, -21,
    -50, -57, -14, 14, 129, -129, -86, 86, 57, 50, 93, 98, 45, 62, 81, -81,
    -80, -75, -134, 134, 9, -9, -68, -39, -32, 32, 111, -111, -104, -105, -110, 110,
    33, -33, -38, -69, -8, -2, -3, -138, 138, 137, -137, -72, 72, 71, 36, 107,
    102, 41, 66, 77, 78, 65, 42, 101, 90, 53, 54, 89, -89, -126, 126, 17,
    -17, -54, -53, -18, 18, 125, -125, -90, -101, -114, 114, 29, -29, -42, -65, -60,
    -47, -24, 24, 119, -119, -96, -95, -120, 120, 23, -23, -48, -59, -12, 12, 131,
    -131, -84, 84, 59, 48, 95, 96, 47, 60, 83, -83, -78, -77, -132, 132, 11,
    -11, -66, -41, -30, 30, 113, -113, -102, -107, -108, 108, 35, -35, -36, -71, -6,
]

FIRST = [
    (0, 10), (2, 4), (5, 9), (6, 8), (23, 57), (24, 27), (25, 26), (28, 56),
    (29, 55), (30, 31), (32, 54), (33, 53), (35, 39), (36, 38), (41, 51),
    (42, 50), (43, 49), (44, 48), (45, 47), (62, 66), (63, 65), (77, 81),
    (78, 80), (83, 93), (84, 92), (85, 91), (86, 90), (87, 89), (98, 102),
    (99, 101),
]
HASHES = {
    144: 'ee3ebcb2aa4700c069fc3b6b1b76396a47ec1fcf7b0910345673286a8f1c14c2',
    278: 'f47f6fcf4217222f3498d963a82e91fe3e9215950fde0c3e9f620447a378296f',
}


def insert_copy():
    z = [x for x in ORDER if 6 <= abs(x) <= 137]
    assert z[88] == 6 and z[176] == -8
    z.insert(176, z.pop(88))
    copy = [-274, 274, 141] + [x + (136 if x > 0 else -136) for x in z] + [-141]
    result = []
    for x in ORDER:
        if x == -140:
            result.extend(copy)
        if abs(x) > 140:
            x += 134 if x > 0 else -134
        result.append(x)
    return result


def blocked_visits(path, offsets):
    """Enumerate first, then check that every candidate is physical and fails."""
    twigs = {p for p, group in path.desc.items()
             if group and all(not path.desc[h] for h in group)}
    assert twigs == {p+s for s in offsets for p in range(53, 58)}
    expected = []
    for s in offsets:
        for p in range(53, 58):
            i, j = 140-p+s, 72+p+s
            assert path.desc[p+s] == {68-p+s, i, j}
            assert 68-p+s < p+s < i < j
            k = (93 if p < 57 else 102) + s
            assert i < k < j and path.direction[k] == 1
            assert [wind(path, k, x) for x in (i, i+1, j, j+1)] == [-1]*4
            expected.append((p+s, i, j, True, False, False))
    assert list(visit_tests(path)) == expected
    return len(expected)


def isolated_excursions(path):
    """Check every positive step, including those outside the two copies."""
    positive = {h for h in path.charge if path.direction[h] == 1}
    result = {}
    for p in positive:
        direct = children(path, p)
        assert len(direct) >= 2
        if direct & positive:
            continue
        hits = sorted(direct | {p})
        assert len(hits) % 2 == 0
        def flux(x):
            return sum(path.charge[h] for h in hits if h < x)
        if any(flux(k) and flux(k+1) for k in positive):
            continue
        pairs = [(i, j) for i, j in pairwise(hits) if flux(i+1)]
        assert pairs == list(zip(hits[::2], hits[1::2]))
        result[p] = [(i, j) for i, j in pairs if p not in (i, j)]
    return result


def branch_shortcut(path, p, i, j):
    """Remove the entire span of a subtree using its outermost leaf steps."""
    group = {p} | path.desc[p]
    assert (min(group), max(group)) == (i, j)
    assert not path.desc[i] and not path.desc[j]
    assert 0 < i < j < path.n-2 and i % 2 == j % 2
    assert all(path.desc[k] <= set(range(i, j+1)) for k in path.charge if i <= k <= j)
    outer = Path([r[:i+1] + r[j+1:] for r in path.rows], 1)
    outer.check_core()
    block, _, bad = restriction(path, i, j)
    assert not bad
    block.check_active()
    assert sum(block.charge.values()) == outer.charge[i]
    substitute(path, i, j, block, outer)
    return outer.n


def check(order):
    n = len(order)//2
    assert sorted(order) == list(range(-n, 0)) + list(range(1, n+1))
    assert sha256(dumps(order, separators=(',', ':')).encode()).hexdigest() == HASHES[n]
    ranks = {x: rank for rank, x in enumerate(order)}
    rows = [[ranks[t*j] for j in range(1, n+1)] for t in (1, -1)]
    path = Path(rows, 1)
    path.check_core()
    assert len(path.bits) == 3*n - 2
    assert all(any(wind(path, k, x) for k in path.charge) for x in range(1, n-1))
    assert 0 in children(path, 2) and path.direction[n-2] == -1
    big = n == 278
    offsets = [0, 136] if big else [0]
    assert len(path.charge) == (244 if big else 126)
    assert sum(path.direction[k] == 1 for k in path.charge) == (52 if big else 27)
    visits = blocked_visits(path, offsets)
    isolated = isolated_excursions(path)
    expected = {35: [(105, 107)], 78: [(60, 62)]}
    if big:
        expected.update({171: [(241, 243)], 214: [(196, 198)]})
        assert all(path.desc[i] or path.desc[j]
                   for pairs in isolated.values() for i, j in pairs)
    else:
        expected[4] = [(138, 140)]
        assert {wind(path, 0, k) for k in range(1, n-1)} == {1, 2}
    assert isolated == expected
    pairs = FIRST + ([(i+136, j+136) for i, j in FIRST[2:]] if big else [])
    assert len(check_weave(path, pairs)) == (128 if big else 66)
    print(f'{n} columns, {len(path.bits)} labels, {len(pairs)} pairs, '
          f'{visits} visits fail both tests.', flush=True)
    size = branch_shortcut(path, 66, 8, 132)
    print(f'The complete subtree shortcut from 8 to 132 leaves {size} columns.', flush=True)
    assert fold(path.compass)
    print('The interval test accepts the map.', flush=True)
    return path


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    sys.setrecursionlimit(max(4000, sys.getrecursionlimit()))
    check(ORDER)
    check(insert_copy())
