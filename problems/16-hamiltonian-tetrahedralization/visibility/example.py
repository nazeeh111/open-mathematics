"""Check the four maximal lists, their regular completions and the one-flip repairs."""

import sys
from collections import Counter
from pathlib import Path
from functools import cache
from fractions import Fraction
from itertools import combinations, product


AXES = tuple(tuple(t if i == j else 0 for j in range(3))
             for i in range(3) for t in (-5, 5))
POINTS = AXES + tuple(product((-2, 2), repeat=3))
SITES = tuple(range(len(POINTS)))
VIEW = (81, 74, 60, 3)


@cache
def plane(face):
    a, b, c = [POINTS[i] for i in face]
    x, y, z = [u - v for u, v in zip(b, a)]
    l, m, h = [u - v for u, v in zip(c, a)]
    i, j, k = y*h - m*z, z*l - h*x, x*m - l*y
    assert (i, j, k) != (0, 0, 0)
    return i, j, k, -(a[0]*i + a[1]*j + a[2]*k)


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


@cache
def side(f, v):
    return dot(plane(f), (*POINTS[v], 1))


def separate(a, b):
    """Construct a plane strictly separating the noncommon vertices."""
    total = [0] * 4
    for f in combinations(sorted(set(a) | set(b)), 3):
        if min(side(f, i) for i in a) >= 0 and max(side(f, i) for i in b) <= 0:
            sign = 1
        elif max(side(f, i) for i in a) <= 0 and min(side(f, i) for i in b) >= 0:
            sign = -1
        else:
            continue
        for k, c in enumerate(plane(f)):
            total[k] += sign * c
    for i in set(a) | set(b):
        z = dot(total, (*POINTS[i], 1))
        assert (z > 0) - (z < 0) == (i in a) - (i in b)


def lower_gaps(mesh, heights):
    """Scale each height gap by the sixfold volume of its supporting cell."""
    gaps = []
    for t in mesh:
        det = abs(side(t[:3], t[3]))
        faces = {v: tuple(w for w in t if w != v) for v in t}
        for i in SITES:
            if i in t:
                continue
            predicted = sum(heights[v] * Fraction(side(f, i), side(f, v))
                            for v, f in faces.items())
            gap = (heights[i] - predicted)*det
            assert gap > 0 and gap.denominator == 1
            gaps.append(int(gap))
    return gaps


HEIGHTS = [
    [1, -1, -4, -4, 3, 6, 0, -4, 1, -6, -1, 2, 0, 3],
    [3, 0, -3, -4, 3, 3, 2, -4, 1, -6, 0, 1, -1, 2],
    [1, 1, -4, -3, 1, 5, 0, -4, 0, -5, -1, 2, 0, 1],
    [0, 1, -4, -2, 2, 5, 0, -4, 0, -5, 0, 2, 0, 1],
]


def decode(word):
    t = tuple(int(i, 16) for i in word)
    assert tuple(sorted(set(t))) == t and len(t) == 4 and t[-1] < 14
    return t


def lists():
    for p in ("135D 1359", "359D 139D 159D"):
        for q in ("123A 13AC 14AC 34AC 234A", "123C 12AC 14AC 24AC 234C"):
            words = [p, "1579 157B 257B 127B 1279 1239", q,
                     "2349 3489 0389 0489 0249 0279 0579"]
            yield [decode(w) for w in " ".join(words).split()]


def check(mesh, heights, facets, repair):
    assert len(set(mesh)) == len(mesh)
    assert all(side(t[:3], t[3]) for t in mesh)
    for a, b in combinations(mesh, 2):
        separate(a, b)
    assert sum(abs(side(t[:3], t[3])) for t in mesh) == 1200
    count = Counter(f for t in mesh for f in combinations(t, 3))
    assert set(count.values()) == {1, 2}
    assert {f for f in count if count[f] == 1} == facets
    gaps = lower_gaps(mesh, heights)
    graph = {i: set() for i in range(1, len(mesh)+1)}
    back = []
    for i, t in enumerate(mesh):
        common = []
        for j, u in enumerate(mesh[:i]):
            f = tuple(sorted(set(t) & set(u)))
            common.append(set(f))
            if len(f) == 3:
                graph[i+1].add(j+1)
                graph[j+1].add(i+1)
                a, = set(u) - set(f)
                b, = set(t) - set(f)
                assert side(f, a) * side(f, b) < 0
                if side(f, a) * dot(plane(f), VIEW) < 0:
                    back.append((u, t, f))
        if i and (repair or i < len(mesh)-1):
            assert len(common[-1]) == 3
        if i and repair:
            whole = [s for s in common if len(s) == 3]
            assert 1 <= len(whole) <= 2
            assert all(any(s <= h for h in whole) for s in common)
    if repair:
        assert back == [(decode("0469"), decode("2469"), (4, 6, 9))]
        assert set(mesh[-5]) & set(mesh[-3]) == {0, 6, 9}
    else:
        assert not back
        assert graph[len(mesh)] == {len(mesh)-3}
        assert abs(side(mesh[-1][:3], mesh[-1][-1])) == 25
    return graph, min(gaps)

def main():
    facets = set()
    for f in combinations(SITES, 3):
        assert dot(plane(f), VIEW)
        s = [side(f, v) for v in SITES if v not in f]
        if max(s) <= 0 or min(s) >= 0:
            assert 0 not in s
            facets.add(f)
    assert len(facets) == 24 and set().union(*facets) == set(SITES)
    assert sum(abs(side(f, 0)) for f in facets) == 1200
    assert {f for f in facets if 6 in f} == {(0, 2, 6), (0, 4, 6), (2, 4, 6)}
    print("Boundary and least absolute viewpoint determinant", len(facets),
          min(abs(dot(plane(f), VIEW)) for f in combinations(SITES, 3)))

    expected = []
    for k, path in enumerate(lists()):
        assert set().union(*path) == set(SITES) - {6}
        expected.append([sum(1 << i for i in t) for t in path])
        assert path[-4:] == [decode(w) for w in ("0489", "0249", "0279", "0579")]
        old = path + [decode("0246")]
        new = path[:-3] + [decode(w) for w in ("0469", "2469", "0269")] + path[-2:]
        high = HEIGHTS[k].copy()
        high[6] += 1
        graph, a = check(old, high, facets, False)
        _, b = check(new, HEIGHTS[k], facets, True)
        print("Row, old size, new size, least scaled gaps", k, len(old), len(new), a, b)
        if k == 0:
            critical = {1: {2}, 21: {18}, 4: {3, 5, 6}, 5: {4, 6}, 6: {4, 5, 7},
                        15: {14, 16, 17}, 16: {15, 17}, 17: {15, 16, 18},
                        19: {7, 18, 20}, 20: {3, 19}}
            assert all(graph[i] == neighbors for i, neighbors in critical.items())
    for filename in sys.argv[1:]:
        lines = Path(filename).read_text().splitlines()
        found = [list(map(int, row.split()[1:])) for row in lines if row.startswith("Order ")]
        assert sorted(expected) == sorted(found)
        print("All four orders agree with", filename)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
