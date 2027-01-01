"""Generate and check one integer example for Theorem 1.1.

The candidate generator adapts the sparse harmonic drawing in
pentagons/family.py and the plane propagation in hard-instance/generate.py
of open-mathematics, problem 16, revision 81338b27. Only the exact integer
support tests determine acceptance. There are no floating-point predicates.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, pairwise
import json
import sys

from three_arms import local, verify


def layout(faces, pairs):
    """Solve the interior graph Laplacian by eliminating low-degree sites."""
    outer = faces[0]
    neighbors = defaultdict(dict)
    for a, b in pairs:
        neighbors[a][b] = neighbors[b][a] = Fraction(1)
    saved = []
    while len(neighbors) > 3:
        v = min((x for x in neighbors if x not in outer),
                key=lambda x: (len(neighbors[x]), x))
        row = neighbors.pop(v)
        weight = sum(row.values())
        saved.append((v, row, weight))
        for a in row:
            del neighbors[a][v]
        for a, b in combinations(row, 2):
            e = neighbors[a].get(b, 0) + row[a] * row[b] / weight
            neighbors[a][b] = neighbors[b][a] = e
    xy = dict(zip(outer, ((0, 0), (1, 0), (0, 1)), strict=True))
    while saved:
        v, row, weight = saved.pop()
        xy[v] = tuple(sum(w * xy[a][i] for a, w in row.items()) / weight
                      for i in range(2))
    return xy


def lift(faces, pairs):
    xy = layout(faces, pairs)
    planes = {1: (0, 0, 0)}
    queue = [1]
    for i in queue:
        gx, gy, h = planes[i]
        tri = faces[i]
        for j, c in enumerate(tri):
            a, b = tri[j - 2], tri[j - 1]
            other, = pairs[tuple(sorted((a, b)))] - {i}
            if other == 0:
                continue
            x, y = xy[a]
            dx, dy = xy[b][0] - x, xy[b][1] - y
            side = dx * (xy[c][1] - y) - dy * (xy[c][0] - x)
            assert side
            sign = 1 if side > 0 else -1
            new = gx + sign * dy, gy - sign * dx, h + sign * (dx * y - dy * x)
            if other not in planes:
                planes[other] = new
                queue.append(other)
            assert planes[other] == new
    assert len(planes) == len(faces) - 1
    height = {}
    for t, (gx, gy, h) in planes.items():
        for v in faces[t]:
            val = gx * xy[v][0] + gy * xy[v][1] + h
            assert height.setdefault(v, val) == val
    base, u, v = [height[i] for i in faces[0]]
    result = []
    for i in range(len(xy)):
        x, y = xy[i]
        z = height[i] - base - (u - base) * x - (v - base) * y
        result.append(tuple(round(t * 10**60) for t in (x, y, z)))
    return result


def plane(a, b, c):
    x, y, z = (i - j for i, j in zip(b, a))
    u, v, w = (i - j for i, j in zip(c, a))
    p, q, r = y * w - z * v, z * u - x * w, x * v - y * u
    return p, q, r, -(p * a[0] + q * a[1] + r * a[2])


def check(vertices, faces, apex, order, wide):
    assert len(vertices) == len(set(vertices)) == 862
    assert len(faces) == len(set(map(frozenset, faces))) == 1720
    assert len(order) == len(set(order)) == 1715
    assert set(order) == {i for i, t in enumerate(faces) if apex not in t}
    assert set().union(*faces) == set(range(len(vertices)))
    whole = cone = 0
    for t in faces:
        a, b, c, d = plane(*(vertices[x] for x in t))
        sign = None
        for j, (x, y, z) in enumerate(vertices):
            value = a * x + b * y + c * z + d
            if j in t:
                assert value == 0
                continue
            assert value
            if sign is None:
                sign = 1 if value > 0 else -1
            assert sign * value > 0
            if j == apex:
                cone += abs(value)
        # The outward-oriented boundary gives six times the volume.
        whole += sign * d
    assert whole == cone and cone > 0
    cells = [tuple(sorted((*faces[i], apex))) for i in order]
    incidence = Counter(z for cell in cells for z in combinations(cell, 3))
    assert set(incidence.values()) == {1, 2}
    assert {t for t in incidence if incidence[t] == 1} == {tuple(sorted(t)) for t in faces}
    crossings = Counter()
    for first, second in pairwise(cells):
        common = set(first) & set(second)
        assert len(common) == 3 and apex in common
        assert incidence[tuple(sorted(common))] == 2
        rim = frozenset(common - {apex})
        if rim in wide:
            crossings[wide[rim]] += 1
    assert sorted(crossings.values()) == [4, 4, 5, 5, 5, 5]
    return cells


def main():
    local()
    faces, apex, order, wide = verify((2,), 2, export=True)
    edges = defaultdict(set)
    for j, t in enumerate(faces):
        for a, b in combinations(sorted(t), 2):
            edges[a, b].add(j)
    vertices = lift(faces, edges)
    cells = check(vertices, faces, apex, order, wide)
    payload = {'vertices': vertices, 'facets': faces, 'apex': apex, 'order': cells,
               'rims': [[sorted(key), wide[key]] for key in sorted(wide, key=sorted)]}
    raw = (json.dumps(payload, sort_keys=True, separators=(',', ':')) + '\n').encode()
    digest = sha256(raw).hexdigest()
    assert digest == '32491ed00eb557f283dd3a45842e0957217053046a1a213ca1115c6bca41b54f'
    if sys.argv[1:] == ['--json']:
        sys.stdout.buffer.write(raw)
    else:
        assert not sys.argv[1:]
        print('862 integer sites, 1720 strict facets, 1715 positive cells, all',
              'volumes, faces, consecutive contacts and six loads verified.')
        print('Apex', apex, 'SHA-256 of JSON', digest)


if __name__ == '__main__':
    main()
