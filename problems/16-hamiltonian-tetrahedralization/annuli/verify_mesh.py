"""Independent reader for example.json. Uses only the integer coordinates and incidence data."""
from collections import defaultdict
from itertools import combinations, pairwise
from math import gcd
from pathlib import Path
import json

if not __debug__:
    raise SystemExit("enable assertions")


def plane(a, b, c):
    x, y, z = a
    i, j, k = (r-s for r, s in zip(b, a))
    l, m, n = (r-s for r, s in zip(c, a))
    A, B, C = j*n-k*m, k*l-i*n, i*m-j*l
    scale = gcd(A, B, C)
    assert scale
    A, B, C = A//scale, B//scale, C//scale
    return A, B, C, -A*x-B*y-C*z


def sign(f, v):
    a, b, c, d = f
    x, y, z = v
    return a*x+b*y+c*z+d


def hull(points, surface, m):
    n = len(points)
    assert len(surface) == 2*n-4
    by_face, exposed, eq = defaultdict(list), set(), {}
    for t in surface:
        a, b, c, = sorted(t)
        f = plane(points[a], points[b], points[c])
        vals = [sign(f, x) for x in points]
        if min(vals) < 0:
            vals = [-x for x in vals]
            f = tuple(-x for x in f)
        assert min(vals) == 0 and max(vals) > 0, ("support", t)
        eq[t] = f
        zeros = frozenset(j for j, x in enumerate(vals) if x == 0)
        assert t <= zeros and len(zeros) in (3, m)
        by_face[zeros].append(t)
        if len(zeros) == 3:
            exposed.update(zeros)
    assert exposed == set(range(n))
    polygons = [z for z in by_face if len(z) > 3]
    assert len(polygons) == 2
    for z in polygons:
        assert len(by_face[z]) == m-2
        ids = sorted(z)
        def area(a, b, c):
            x, y, _ = points[a]
            u, v, _ = points[b]
            h, k, _ = points[c]
            return (u-x)*(k-y)-(v-y)*(h-x)
        # The labels on both nonagons occur in strict convex order.
        assert all(area(*tri) > 0 for tri in combinations(ids, 3))
        faces = by_face[z]
        assert sum(area(*sorted(t)) for t in faces) == sum(
            area(ids[0], a, b) for a, b in pairwise(ids[1:]))
        edges = set()
        for t in faces:
            edges.update(combinations(sorted(t), 2))
        assert len(edges) == 2*m-3
        for (a, b), (c, d) in combinations(edges, 2):
            assert not (a < c < b < d or c < a < d < b)
    return eq


def rings(cycle, data):
    # Recover the used sides of the sphere directly from the Hamiltonian order.
    used = {tuple(sorted(x & y)) for x, y in pairwise(cycle+[cycle[0]])}
    assert len(used) == len(cycle) and all(len(e) == 2 for e in used)
    m, layers = data["width"], data["layers"]
    assert len(data["cuts"]) == layers
    start = [i for i in range(m) if tuple(sorted((i, (i+1) % m))) in used]
    assert len(start) == 6
    for j, bits in enumerate(data["cuts"]):
        assert len(bits) == 6 and set(bits) <= {"0", "1"}
        rim = set()
        ring = set()
        def lo(i):
            return j*m+i % m
        def hi(i):
            return (j+1)*m+i % m
        for i in range(m):
            e = tuple(sorted((lo(i), lo(i+1))))
            if e in used:
                rim.add(i)
            for a in (i, i+1):
                if (lo(a), hi(i)) not in used:
                    ring.add((lo(a), hi(i)))
        assert len(rim) == len(ring) == 6 and rim == set(start)
        assert ring == {(lo(i+int(b)), hi(i)) for i, b in zip(start, bits)}
        start = [(i+int(b)-1) % m for i, b in zip(start, bits)]
    assert sorted(start) == [0, 1, 2, 5, 6, 7]


def verify(d):
    m, length, points = d["width"], d["layers"], d["points"]
    assert (m, length) == (9, 48)
    assert all(len(x) == 3 and all(type(y) is int for y in x) for x in points)
    p = (length+1)*m
    n = len(points)
    assert n == p+3 and len(set(map(tuple, points))) == n
    path = list(map(frozenset, d["order"]))
    assert all(len(t) == 4 and p in t and
               all(type(x) is int and 0 <= x < n for x in t) for t in path)
    assert len(path) == len(set(path)) == 2*p-3
    assert all(len(q & r) == 3 for q, r in pairwise(path))
    f = frozenset(d["section"])
    assert len(f) == 3 and f <= set(range(p))
    cycle = [f]+[q-{p} for q in path[1:-1]]
    assert all(max(t) < p for t in cycle)
    rings(cycle, d)
    surface = set(cycle)
    assert len(surface) == len(cycle)
    eq = hull(points[:p], surface, m)
    # Each new point sees just the stated true facet. Keep the other faces.
    seams = [f] + [frozenset(z) | {p} for z in d["contacts"]]
    assert len(seams) == len(set(seams)) == 3
    assert [path[0] & path[1], path[-1] & path[-2]] == seams[1:]
    assert path[0] == seams[1] | {p+1} and path[-1] == seams[2] | {p+2}
    for i, t in enumerate(seams, p):
        assert t in surface
        assert all((sign(g, points[i]) < 0 if z == t else sign(g, points[i]) > 0)
                   for z, g in eq.items())
        del eq[t]
        surface.remove(t)
        for a, b in combinations(t, 2):
            z = frozenset([a, b, i])
            surface.add(z)
            g = plane(*(points[v] for v in z))
            x, = t-{a, b}
            if sign(g, points[x]) < 0:
                g = tuple(-a for a in g)
            assert all(sign(g, points[v]) > 0 for v in range(i) if v not in z)
            eq[z] = g
    assert eq == hull(points, surface, m)
    # It is even a pull from p of the assembled polytope.
    assert {q-{p} for q in path} == {z for z in surface if p not in z}
    assert all(sign(plane(*(points[v] for v in q-{p})), points[p]) for q in path)
    # Both tips are on the host side. The section is precisely the triangle.
    assert all(sign(plane(*(points[v] for v in f)), points[i]) *
               sign(plane(*(points[v] for v in f)), points[p]) > 0
               for i in (p+1, p+2))
    for edge in combinations(f, 2):
        planes = {eq[z] for z in surface if set(edge) <= z}
        assert len(planes) == 2
    return n, len(path), len(surface)-2*(m-3)


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("example.json").read_bytes())
    print("vertices, tetrahedra, facets", *verify(data))
