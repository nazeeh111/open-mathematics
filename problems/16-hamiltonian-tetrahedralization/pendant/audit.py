"""Independent check of the complete meshes in examples.json.

Use affine rational coordinates. Do not read the generator, or use
any assumed sector order or any of the replacement templates.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations
import json
from pathlib import Path


def minus(p, q):
    return tuple(a-b for a, b in zip(p, q))


def cross(a, b):
    return tuple(a[j-2]*b[j-1] - a[j-1]*b[j-2] for j in range(3))


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def check(name, item):
    def affine(x, y, z, w):
        assert z+w > 0
        return tuple(Fraction(v, z+w) for v in [x, y, z])

    pt = {v: affine(*r) for v, r in item['points'].items()}
    V = frozenset(pt)
    assert len(V) == len(set(pt.values()))

    @cache
    def normal(a, b, c):
        z = cross(minus(pt[b], pt[a]), minus(pt[c], pt[a]))
        assert any(z)
        return z

    @cache
    def vol(a, b, c, d):
        return dot(normal(a, b, c), minus(pt[d], pt[a]))

    def facets(vertices):
        result = set()
        for t in combinations(sorted(vertices), 3):
            values = {x: vol(*t, x) for x in vertices}
            assert any(values.values())
            if min(values.values()) == 0 or max(values.values()) == 0:
                result.add(frozenset(v for v in vertices if values[v] == 0))
        return result

    boundary = facets(V)
    assert boundary == set(map(frozenset, item['facets']))
    edges = {u & v for u, v in combinations(boundary, 2) if len(u & v) == 2}
    assert all(sum(v in e for e in edges) >= 3 for v in V)
    assert len(V)-len(edges)+len(boundary) == 2
    apex = item['apex']
    inner = V - frozenset().union(*(f for f in boundary if apex in f))
    assert inner == frozenset(item['inner']) and inner in boundary
    assert {e for e in edges if e <= inner} == {
        f & inner for f in boundary if len(f & inner) == 2}
    assert sum(e <= inner for e in edges) == len(inner)

    # A fan at one vertex of each supporting polygon gives the hull
    # volume by averaging the volumes of cones from all vertices.
    hull = Fraction(0)
    for f in boundary:
        a = min(f)
        rim = [e for e in edges if e <= f]
        assert len(rim) == len(f) and all(sum(x in e for e in rim) == 2 for x in f)
        for e in rim:
            if a not in e:
                b, c = sorted(e)
                hull += sum(abs(vol(a, b, c, z)) for z in V)/len(V)

    # Opposite parts of an affine circuit witness a nonfacial intersection.
    circuits = []
    for n in [4, 5]:
        for u in combinations(sorted(V), n):
            if n == 4:
                if vol(*u):
                    continue
                tip = next(j for j in V if vol(*u[:3], j))
                last = (tip,)
            else:
                last = ()
            minors = [(-1)**i * vol(*u[:i], *u[i+1:], *last) for i in range(n)]
            if 0 in minors:
                assert n == 5
                continue
            left = frozenset(v for v, k in zip(u, minors) if k > 0)
            right = frozenset(u) - left
            assert min(len(left), len(right)) >= 2
            circuits.append((left, right))

    cells = list(map(frozenset, item['order']))
    assert len(set(cells)) == len(cells)
    assert frozenset().union(*cells) == V
    for a in cells:
        assert len(a) == 4 and vol(*sorted(a))
    for a, b in combinations(cells, 2):
        assert not any((l <= a and r <= b) or (l <= b and r <= a) for l, r in circuits), (name, a, b)
    assert sum(abs(vol(*sorted(t))) for t in cells) == hull
    count = Counter(frozenset(f) for t in cells for f in combinations(t, 3))
    for t, k in count.items():
        assert k == (1 if any(t <= f for f in boundary) else 2)
    assert sum(k == 1 for k in count.values()) == 2*len(V)-4
    joins = [a & b for a, b in zip(cells, cells[1:])]
    if 'q' in pt:
        assert item['contacts'] == ['CGq', 'Gpq']
        for contact, cell in zip(item['contacts'], [cells[0], cells[-1]]):
            f = frozenset(contact)
            assert f < cell and f in boundary and count[f] == 1
        old = V-{'q'}
        face = frozenset('pCG')
        before = facets(old)
        assert face in before
        visible, flat = set(), set()
        for f in before:
            a, b, c = sorted(f)[:3]
            s = vol(a, b, c, next(iter(old-f)))*vol(a, b, c, 'q')
            if s < 0:
                visible.add(f)
            elif s == 0:
                flat.add(f)
        assert visible == {face}
        expected = {'ordinary join': [], 'partial flat join': ['pCI'],
                    'full flat join': ['pCD']}
        assert flat == set(map(frozenset, expected[name]))
    else:
        assert not item['contacts']
        joins.append(cells[-1] & cells[0])
    assert all(len(j) == 3 and count[j] == 2 for j in joins)
    assert len(joins) == len(set(joins))
    print(name, len(cells), 'cells,', len(joins), 'contacts, six-volume', hull)
    return len(cells), len(joins)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    data = json.loads(Path(__file__).with_name('examples.json').read_text())
    assert len(data) == 9
    scores = [check(k, d) for k, d in data.items()]
    assert tuple(map(sum, zip(*scores))) == (88, 85)
