"""Verify the example independently, using exact separating planes.

Each point is (x, y, z, w) in positive homogeneous coordinates.
No code from the builder or the census is used.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
import json
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

RING = (3, 9, 10, 4)
BASE = frozenset((12, 13, 14))
APEX = 15


class Geometry:
    def __init__(self, points):
        self.points = points
        assert len(points) == 18
        assert all(len(p) == 4 and p[3] > 0 and all(type(x) is int for x in p)
                   for p in points)
        self.perms = [(cols, (-1) ** sum(a > b for a, b in combinations(cols, 2)))
                      for cols in permutations(range(4))]

    @cache
    def det(self, i, j, k, w):
        rows = [self.points[v] for v in (i, j, k, w)]
        return sum(s * prod(r[c] for r, c in zip(rows, cols)) for cols, s in self.perms)

    def size(self, cell):
        return Fraction(abs(self.det(*sorted(cell))), prod(self.points[i][3] for i in cell))

    @cache
    def facets(self, vertices):
        result = set()
        for f in combinations(sorted(vertices), 3):
            signs = {x: self.det(*f, x) for x in vertices}
            lo, hi = min(signs.values()), max(signs.values())
            assert lo < hi
            if lo * hi == 0:
                result.add(frozenset(x for x in vertices if signs[x] == 0))
        # All sites are extreme. The tight faces at each intersect
        # the vertex list in precisely this site.
        for v in vertices:
            assert vertices.intersection(*(f for f in result if v in f)) == {v}
        return result

    @cache
    def proper(self, a, b):
        # Sum oriented linear forms, all nonnegative on a and
        # nonpositive on b, until strict off their common vertices.
        # Such a sum exposes precisely the common face on each side.
        must = set(a ^ b)
        for f in combinations(sorted(a | b), 3):
            if not (a & b).issubset(f):
                continue
            s = {x: self.det(*f, x) for x in a | b}
            for sign in (-1, 1):
                if (all(sign * s[x] >= 0 for x in a)
                        and all(sign * s[x] <= 0 for x in b)):
                    must.difference_update(x for x, val in s.items() if val)
            if not must:
                return True
        return False

    def mesh(self, vertices, cells, check_order=True):
        assert cells and len(cells) == len(set(cells))
        assert frozenset().union(*cells) == vertices
        facets = self.facets(vertices)
        table = defaultdict(list)
        for t in cells:
            assert len(t) == 4 and self.size(t) > 0
            for i in t:
                table[t - {i}].append(self.det(*sorted(t - {i}), i))
        assert all(len(v) == 1 or (len(v) == 2 and v[0] * v[1] < 0) for v in table.values())
        boundary = {f for f in table if len(table[f]) == 1}
        assert all(sum(f <= g for g in facets) == 1 for f in boundary)
        for g in facets:
            faces = [f for f in boundary if f <= g]
            assert 3 <= len(g) <= 4 and len(faces) == len(g) - 2
            if len(g) == 4:
                a, b = faces
                u, v = sorted(a & b)
                x, = a - b
                y, = b - a
                z = min(vertices - g)
                assert self.det(u, v, z, x) * self.det(u, v, z, y) < 0
        for a, b in combinations(cells, 2):
            assert self.proper(a, b)
        # Closed subcomplex of the hull, with the same volume as
        # the cone decomposition using its own boundary triangles.
        pole = min(vertices)
        total = sum(self.size(t) for t in cells)
        assert total == sum(self.size(f | {pole}) for f in boundary if pole not in f)
        if check_order:
            assert all(len(a & b) == 3 for a, b in zip(cells, cells[1:]))
        return boundary


def orders(tri):
    # No contraction or cycle heuristic. Start at each specified side,
    # follow triangle adjacencies, and count the spanning orders. For
    # a double visit restart at the prescribed third side.
    ports = [{x, y} for x, y in zip(RING, RING[1:] + RING[:1])]
    owner = []
    for p in ports:
        i, = [i for i, f in enumerate(tri) if p <= f]
        owner.append(i)
    adj = [{j for j, g in enumerate(tri) if len(f & g) == 2} for f in tri]

    @cache
    def rec(i, left, ends):
        if i == ends[0]:
            if len(ends) == 1:
                return int(not left)
            if ends[1] not in left:
                return 0
            return rec(ends[1], left - {ends[1]}, ends[2:])
        return sum(rec(j, left - {j}, ends) for j in adj[i] & left)

    def solve(indices):
        first, *rest = [owner[i] for i in indices]
        return rec(first, frozenset(range(len(tri))) - {first}, tuple(rest))

    return [solve(s) for s in ((3, 0), (1, 3), (0, 1, 2, 3), (2, 3),
                               (0, 2), (1, 2), (0, 1), (3, 0, 1, 2))]


def audit(row):
    geo = Geometry(row["points"])
    inner, band, host, path = [list(map(frozenset, row[k]))
                               for k in ("inner", "band", "host", "path")]
    assert (len(inner), len(band), len(host), len(path)) == (18, 7, 3, 28)
    before = frozenset(range(15))
    enlarged = before | {APEX}
    after = frozenset(range(18))
    old = BASE | {APEX, 16, 17}
    cone = [f | {APEX} for f in inner + band]
    far = set(inner + band)
    assert len(far) == 25
    flat = frozenset(range(4))
    assert geo.facets(before) == (far - {inner[0], inner[1]}) | {BASE, flat}
    assert all(geo.det(*sorted(BASE), v) * geo.det(*sorted(BASE), w) < 0
               for v in before - BASE for w in after - before)
    assert all(sum(set(e) <= f for f in geo.facets(after)) == 2
               for e in combinations(BASE, 2))
    assert geo.facets(before) | geo.facets(old) == geo.facets(after) | {BASE}
    old_bd = geo.mesh(old, host)
    assert host[1] == BASE | {APEX} and BASE in old_bd
    assert far <= geo.mesh(enlarged, cone, False)
    assert path[0] == host[0] and path[-1] == host[2]
    assert path[0] & path[1] == {12, 13, APEX}
    assert path[-1] & path[-2] == {12, 14, APEX}
    new_bd = geo.mesh(after, path)
    geo.mesh(enlarged, path[1:-1])
    assert new_bd == ((old_bd | far) - {BASE, inner[0], inner[1]}) | {
        frozenset((0, 1, 3)), frozenset((1, 2, 3))}
    assert [f for f in geo.facets(after) if len(f) != 3] == [flat]
    # Exactly the two announced changes of the original cones.
    for pair, replacement in [((0, 1), path[6:8]), ((13, 17), path[15:18])]:
        a, b = [cone[i] for i in pair]
        assert all(t <= a | b for t in replacement)
        assert sum(map(geo.size, replacement)) == geo.size(a) + geo.size(b)
    assert all({6, 9} <= t for t in path[15:18])
    assert [path[i] for i in (1, 2, 12, 13, 14, 25, 26)] == [
        f | {APEX} for f in (band[i] for i in (0, 6, 1, 2, 3, 5, 4))]
    visits = path[3:12] + path[15:25]
    assert set(visits) & set(cone) == {t for i, t in enumerate(cone[:18])
                                        if i not in (0, 1, 13, 17)}
    actual = [path[i] & path[i + 1] for i in (2, 11, 14, 24)]
    assert actual == [{APEX, 4, 3}, {APEX, 3, 9}, {APEX, 9, 10}, {APEX, 10, 4}]
    # The fixed diagonal matters in this local comparison.
    primary = orders(inner)
    assert primary == [0, 6, 10, 4, 6, 0, 4, 0]
    other = orders([frozenset((0, 1, 3)), frozenset((1, 2, 3))] + inner[2:])
    assert other[-1] > 0
    for bad in (path[:4] + path[3:4] + path[5:], path[:2] + path[2:5][::-1] + path[5:]):
        try:
            geo.mesh(after, bad)
        except AssertionError:
            continue
        raise AssertionError("accepted a damaged traversal")
    print("vertices", len(after), "facets", len(geo.facets(after)), "cells", len(path))
    print("visits", len(path[3:12]), len(path[15:25]), "ports", [3, 0, 1, 2])
    print("cone orders", primary, "other diagonal", other)
    print("repeated cell and invalid order rejected")


if __name__ == "__main__":
    audit(json.loads(Path(__file__).with_name("example.json").read_text()))
