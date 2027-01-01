"""Check a polytope from the two-insertion family using only integers.

The candidate generator is adapted from bent-layers/coordinates.py.
The flow check follows polygon-blocks/example.py. Both sources are in
open-mathematics, problem 16, revision 52d968c4.
Only the exact supporting-plane tests determine acceptance. Use --json
to emit the full certificate, including the ordered tetrahedra.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from hashlib import sha256
from itertools import combinations, pairwise
from math import lcm
import json
import sys


def family(k):
    """List the skeleton and its two replacements in cyclic index order."""
    assert k >= 10 and k % 2 == 0
    p = "p"
    g = [f"g{i}" for i in range(2*k)] * 2
    r = [f"r{i}" for i in range(2*k)] * 2
    rank = [*range(0, k, 2), *range(k-1, 0, -2)]
    z = [f"z{i}" for i in range(k)]
    x = [z[i] for i in rank] * 2
    faces = []
    for i in range(2*k):
        faces.extend([(p, g[i], g[i+1]), (r[i+1], g[i], g[i+1]),
                      (g[i], r[i], r[i+1]), (r[i], r[i+1], x[i//2])])
    for j in range(k):
        faces.append((x[j], x[j+1], r[2*j+2]))
    for j in range(k-2):
        faces.append((z[j], z[j+1], z[j+2]))
    skeleton = faces.copy()
    quadrilaterals = []
    for j in (0, k//2):
        center = r[2*j+1]
        assert sum(center in t for t in faces) == 5
        faces = [t for t in faces if center not in t]
        a, b, h = g[2*j], g[2*j+1], x[j]
        y, zed = r[2*j], r[2*j+2]
        u, v, w, c, d, e = (f"{s}{j}" for s in "UVWcde")
        outer = [y, c, d, e, zed]
        for i, (near, far) in enumerate(zip((a, a, b, b), (u, v, v, w))):
            faces.append((outer[i], outer[i+1], near))
            faces.append((outer[i], outer[i+1], far))
        faces.extend([(h, u, y), (u, v, c), (v, w, e), (w, h, zed),
                      (h, u, w), (u, v, w), (a, b, d)])
        quadrilaterals.append({h, u, v, w})
    return skeleton, faces, quadrilaterals


def edge_map(faces):
    graph = defaultdict(set)
    edges = defaultdict(set)
    for i, face in enumerate(faces):
        for a, b in combinations(sorted(face), 2):
            graph[a].add(b)
            graph[b].add(a)
            edges[a, b].add(i)
    assert all(len(t) == 2 for t in edges.values())
    return graph, edges


def rings(graph, v):
    return {v}.union(graph[v], *(graph[x] for x in graph[v]))


def graph_checks(k, skeleton, faces, quadrilaterals):
    core, _ = edge_map(skeleton)
    assert len(core) == 5*k + 1
    assert all(len(n) >= 5 for n in core.values())
    assert all(any({f"z{i}", f"z{i+1}", f"z{i+2}"}.isdisjoint(rings(core, v))
                   for i in range(k-2)) for v in core)
    graph, _ = edge_map(faces)
    assert len(graph) == 5*k+11 and len(faces) == 10*k+18
    assert all(len(n) >= 5 for n in graph.values())
    for block in quadrilaterals:
        assert sorted(len(graph[x] & block) for x in block) == [2, 2, 3, 3]
        assert sum(len(graph[x] - block) == 2 for x in block) == 2
    assert all(any(block.isdisjoint(rings(graph, v)) for block in quadrilaterals)
               for v in graph)
    return graph


def layout(faces, pairs, flat):
    """Solve the interior graph Laplacian by eliminating low-degree sites."""
    outer = faces[0]
    neighbors = defaultdict(dict)
    for a, b in pairs:
        if (a, b) == flat:
            continue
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


def lift(faces, pairs, flat):
    xy = layout(faces, pairs, flat)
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
            if tuple(sorted((a, b))) == flat:
                sign = 0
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
        result.append((x, y, z))
    scales = [lcm(*(p[i].denominator for p in result)) for i in range(3)]
    def integer(w):
        assert w.denominator == 1
        return w.numerator

    return [tuple(integer(w*t) for w, t in zip(scales, p)) for p in result]


def plane(a, b, c):
    x, y, z = (i - j for i, j in zip(b, a))
    u, v, w = (i - j for i, j in zip(c, a))
    p, q, r = y * w - z * v, z * u - x * w, x * v - y * u
    return p, q, r, -(p * a[0] + q * a[1] + r * a[2])



def polygon(faces, edges, flat):
    first, second = sorted(edges[flat])
    a, b = flat
    c, = set(faces[first]) - set(flat)
    d, = set(faces[second]) - set(flat)
    return (a, c, b, d)


def check(points, faces, edges, flat, apex, order, blocks):
    n = len(points)
    assert n == len(set(points)) == 81
    assert len(faces) == len(set(map(frozenset, faces))) == 158
    assert set().union(*faces) == set(range(n))
    assert len(order) == len(set(order)) == 153
    assert set(order) == {i for i, face in enumerate(faces) if apex not in face}
    assert len(edges[flat]) == 2
    quad = polygon(faces, edges, flat)
    whole = cone = 0
    for i, t in enumerate(faces):
        a, b, c, d = plane(*(points[x] for x in t))
        values = [a*x+b*y+c*z+d for x,y,z in points]
        zeros = {x for x, v in enumerate(values) if not v}
        assert zeros == (set(quad) if i in edges[flat] else set(t))
        assert (min(values) == 0) != (max(values) == 0)
        sign = 1 if max(values) > 0 else -1
        whole += sign*d
        cone += abs(values[apex])
    assert whole == cone and cone > 0
    for a, b in pairwise(quad+(quad[0],)):
        vs = [x for x in quad if x not in (a,b)]
        co = plane(points[apex], points[a], points[b])
        values = [sum(u*v for u,v in zip(co, points[t]+(1,))) for t in vs]
        assert values[0]*values[1] > 0
    polygons = [t for i, t in enumerate(faces) if i not in edges[flat]] + [quad]
    boundary = Counter(tuple(sorted(e)) for t in polygons for e in pairwise(t+(t[0],)))
    assert len(boundary) == 236 and len(polygons) == 157
    assert set(boundary.values()) == {2} and set(boundary) == set(edges) - {flat}
    graph = [set() for _ in points]
    for a, b in boundary:
        graph[a].add(b)
        graph[b].add(a)
    for v in range(n):
        near = set().union(*(t for t in polygons if v in t))
        near.update(set().union(*(graph[x] for x in near)))
        assert any(q.isdisjoint(near) for q in blocks)
    cells = [tuple(sorted((*faces[i], apex))) for i in order]
    incidence = defaultdict(list)
    for j, cell in enumerate(cells):
        assert len(set(cell)) == 4
        for t in combinations(cell,3):
            incidence[t].append(j)
    assert {len(v) for v in incidence.values()} == {1,2}
    assert {t for t, v in incidence.items() if len(v)==1} == {tuple(sorted(t)) for t in faces}
    for t, pair in incidence.items():
        if len(pair)==2:
            co = plane(*(points[x] for x in t))
            v, w = [next(iter(set(cells[j])-set(t))) for j in pair]
            values = [sum(u*x for u,x in zip(co, points[t]+(1,))) for t in (v,w)]
            assert values[0]*values[1] < 0
    for first, second in pairwise(cells):
        common = set(first) & set(second)
        assert len(common)==3 and apex in common
        assert len(incidence[tuple(sorted(common))])==2
    return cells, cone, graph


def paths(neighbors):
    """Five vertex-disjoint paths to each nonneighbor of five anchor sites."""
    count = 0
    n = len(neighbors)
    # Vertex v has an incoming copy v and an outgoing copy n + v.
    edges = [{n + i} for i in range(n)] + [set(ns) for ns in neighbors]
    for anchor in range(5):
        start = n + anchor
        for stop in range(n):
            if stop == anchor or stop in neighbors[anchor]:
                continue
            residual = [set(row) for row in edges]
            for _ in range(5):
                previous = {start: start}
                queue = [start]
                for u in queue:
                    if stop in previous:
                        break
                    for v in residual[u]:
                        if v not in previous:
                            previous[v] = u
                            queue.append(v)
                assert stop in previous
                v = stop
                while v != start:
                    u = previous[v]
                    residual[u].remove(v)
                    residual[v].add(u)
                    v = u
            count += 1
    # An integral flow of value five yields five paths with disjoint
    # interiors. At least one anchor survives any four deletions.
    return count


def main():
    skeleton, sphere, qs = family(14)
    graph = graph_checks(14,skeleton,sphere,qs)
    names = sorted(graph)
    lab = {x:i for i,x in enumerate(names)}
    blocks = [{lab[x] for x in q} for q in qs]
    faces = [tuple(lab[x] for x in t) for t in sphere]
    apex = lab["g3"]
    flat = tuple(sorted((lab["z6"],lab["z7"])))
    _, edges = edge_map(faces)
    points = lift(faces, edges, flat)
    order = [
        5, 2, 1, 0, 98, 99, 100, 101, 97, 114, 93, 89, 88, 87, 92,
        91, 96, 95, 94, 90, 86, 82, 83, 84, 79, 78, 74, 70, 66, 67,
        68, 63, 62, 58, 54, 55, 56, 57, 109, 154, 150, 153, 148, 146, 152,
        156, 155, 151, 144, 143, 145, 157, 147, 149, 53, 52, 51, 47, 48, 49,
        50, 108, 127, 126, 107, 46, 45, 44, 43, 39, 40, 41, 42, 38, 37,
        36, 35, 31, 32, 33, 34, 106, 124, 125, 110, 61, 60, 59, 64, 65,
        69, 111, 123, 122, 105, 30, 29, 28, 27, 23, 24, 25, 26, 22, 21,
        20, 19, 15, 16, 17, 18, 104, 120, 121, 112, 77, 73, 72, 71, 76,
        75, 80, 81, 85, 113, 119, 118, 117, 116, 115, 136, 140, 141, 138, 133,
        131, 137, 129, 128, 130, 142, 132, 134, 135, 139, 102, 6, 10, 103, 14,
        13, 12, 11,
    ]
    cells, volume, graph = check(points,faces,edges,flat,apex,order,blocks)
    num = paths(graph)
    assert num == 375
    for face, want in ((faces[order[0]], ("r3", "g2", "g3")),
                       (faces[order[-1]], ("p", "g3", "g4"))):
        touch = [t for t in faces if apex in t and len(set(t) & set(face)) == 2]
        assert touch == [tuple(lab[s] for s in want)]
    raw = dict(names=names, vertices=points, triangles=faces, flat=flat, apex=apex, cells=cells)
    raw = (json.dumps(raw,sort_keys=True,separators=(',',':'))+'\n').encode()
    digest = sha256(raw).hexdigest()
    assert digest == "9bc79f7db99559844c7bc3413b23c2e56a3010bacbe65113d625d4c87a07aae8"
    if sys.argv[1:] == ["--json"]:
        sys.stdout.buffer.write(raw)
    else:
        assert not sys.argv[1:]
        print("81 vertices, 236 edges, 157 facets, one quadrilateral.")
        print("Five internally disjoint paths on", num, "anchor pairs.")
        print("153 tetrahedra, 152 transitions, both prescribed ends.")
        print("Sum of volume determinants", volume)
        print("SHA-256 of JSON", digest)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    main()
