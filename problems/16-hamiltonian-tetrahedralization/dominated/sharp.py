"""Exact convex realizations and sharpness of the three rim lengths.

Every supporting plane is checked on the input points. The path search
uses only the reconstructed hull facets and triangular face adjacency.
No orientation or general position assumption is made about other meshes.
"""

from fractions import Fraction as F
from functools import cache
from itertools import combinations
import json
from pathlib import Path
import sys

CASES = [
    (4, "234 124 014", "0123", "02 03 13"),
    (5, "234 456 246 126 016", "02345", "23 24 25 34 35 45"),
    (6, "123 345 135 015", "012345", ""),
]
BASE = {
    4: [0, 1, None, -1],
    5: [0, F(3, 4), 3, -3, F(-3, 4)],
    6: [0, F(3, 5), F(5, 3), None, F(-5, 3), F(-3, 5)],
}


def unit(t):
    if t is None:
        return F(-1), F(0)
    t = F(t)
    return (1-t*t)/(1+t*t), 2*t/(1+t*t)


def rotate(u, t):
    a, b = unit(t)
    x, y = u
    return a*x-b*y, b*x+a*y


def vertex(u, v):
    den = 1+sum(a*b for a, b in zip(u, v))
    assert den > 0
    return tuple((a+b)/den for a, b in zip(u, v))


def turn(a, b, c):
    x, y = a
    return (b[0]-x)*(c[1]-y) - (c[0]-x)*(b[1]-y)


def lift(x, y, h):
    return (x/(1+h), y/(1+h), 1/(1+h))


def example(k, faces, marks):
    n = 2+len(faces.split())
    green = 'ABCDEF'[:k]
    groups = list(map(int, marks)) + [n]
    normals = []
    wanted = set(map(frozenset, faces.split()))
    origins = {}
    points = {'p': (F(0),)*3}
    for i, g in enumerate(green):
        x, y = unit(BASE[k][i])
        points[g] = lift(4*x, 4*y, F(1))
        for j in range(groups[i], groups[i+1]):
            t = F(2*j+1-groups[i]-groups[i+1], 32)
            normals.append(rotate((x, y), t))
            wanted.add(frozenset((str(j), str((j+1) % n), g)))
        v = str(groups[i])
        origins[v] = frozenset((v, green[i-1], g))
        wanted.add(origins[v])
        wanted.add(frozenset(('p', green[i-1], g)))
    polygon = [vertex(normals[j-1], normals[j]) for j in range(n)]
    diagonals = {(int(a), int(b)) for t in faces.split()
                 for a, b in combinations(sorted(t), 2)
                 if 1 < int(b)-int(a) < n-1}
    assert len(diagonals) == n-3
    for j, v in enumerate(polygon):
        assert turn(polygon[j-2], polygon[j-1], v) > 0
        bends = sum(max(F(0), turn(polygon[a], polygon[b], v))
                    for a, b in diagonals)
        points[str(j)] = lift(*v, bends/10000)
    return points, wanted, origins


def subtract(p, q):
    return tuple(x-y for x, y in zip(p, q))


def volume(p, q, r, s):
    a, b, c = subtract(q, p), subtract(r, p), subtract(s, p)
    return sum(a[i]*(b[i-2]*c[i-1]-b[i-1]*c[i-2]) for i in range(3))


def hull(points):
    facets = set()
    for a, b, c in combinations(points, 3):
        d = {q: volume(points[a], points[b], points[c], p)
             for q, p in points.items()}
        if min(d.values()) == 0 or max(d.values()) == 0:
            f = frozenset(x for x in d if d[x] == 0)
            assert len(f) == 3, f
            facets.add(f)
    assert set().union(*facets) == set(points)
    assert len(facets) == 2*len(points)-4
    return facets


def search(facets, apex, starts=None):
    cells = sorted(''.join(sorted(t | {apex})) for t in facets if apex not in t)
    full = (1 << len(cells)) - 1
    graph = [sum(1 << i for i, b in enumerate(cells)
                 if len(set(a) & set(b)) == 3) for a in cells]

    @cache
    def walk(s, unseen):
        if not unseen:
            return {s: (s,)}
        paths = {}
        steps = graph[s] & unseen
        while steps:
            bit = steps & -steps
            steps -= bit
            for t, rest in walk(bit.bit_length()-1, unseen ^ bit).items():
                paths.setdefault(t, (s, *rest))
        return paths

    if starts is None:
        starts = {str(i): i for i in range(len(cells))}
    else:
        starts = {m: cells.index(''.join(sorted(t | {apex})))
                  for m, t in starts.items()}
    pairs = {}
    for a, i in starts.items():
        ends = walk(i, full ^ (1 << i))
        for b, j in starts.items():
            if j in ends:
                pairs[''.join(sorted((a, b)))] = [cells[z] for z in ends[j]]
    return pairs


def literal_cycle_or_path(points, facets, order, apex):
    assert len(order) == len(set(order))
    assert {frozenset(c) for c in order} == {
        f | {apex} for f in facets if apex not in f}
    for cell in order:
        assert volume(*(points[z] for z in cell))
    for s, t in zip(order, order[1:]):
        assert len(set(s) & set(t)) == 3


def check(k, faces, marks, expected):
    points, wanted, origins = example(k, faces, marks)
    facets = hull(points)
    assert facets == wanted, (k, facets - wanted, wanted - facets)
    pairs = search(facets, 'p', origins)
    assert sorted(pairs) == expected.split(), (k, sorted(pairs))
    for order in pairs.values():
        literal_cycle_or_path(points, facets, order, 'p')
    if k == 6:
        assert not search(facets, 'p')
    # Explicitly rule out interpreting the negative checks as failures
    # on all meshes of the given hull.
    for apex in sorted(set(points)-{'p'}):
        other = search(facets, apex)
        if other:
            path = min(other.values())
            literal_cycle_or_path(points, facets, path, apex)
            break
    else:
        raise AssertionError("No second apex")
    print(k, 'rim sides, pairs', sorted(pairs), 'other apex', apex, 'cells', len(path))
    return {'points': {v: list(map(str, c)) for v, c in sorted(points.items())},
            'facets': sorted(''.join(sorted(f)) for f in facets),
            'pairs': dict(sorted(pairs.items())), 'other_apex': apex, 'path': path}


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    results = [check(*case) for case in CASES]
    filename = Path(__file__).with_name('sharp.json')
    if sys.argv[1:] == ['--write']:
        filename.write_text(json.dumps(results, indent=2)+'\n', encoding='ascii')
    else:
        assert not sys.argv[1:]
        assert json.loads(filename.read_text(encoding='ascii')) == results
