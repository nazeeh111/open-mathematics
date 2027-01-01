"""An exact five-connected example with one quadrilateral and a blue edge."""

from itertools import combinations
from math import comb

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def sub(a, b):
    return tuple(x - y for x, y in zip(a, b))


def det(a, b, c, d):
    ab = sub(points[b], points[a])
    ac = sub(points[c], points[a])
    ad = sub(points[d], points[a])
    return sum(
        ab[i] * (ac[i - 2] * ad[i - 1] - ac[i - 1] * ad[i - 2])
        for i in range(3)
    )


def hull(sites):
    facets = set()
    for face in combinations(sites, 3):
        d = {u: det(*face, u) for u in sites}
        if min(d.values()) < 0 < max(d.values()):
            continue
        assert any(d.values())
        facets.add(frozenset(u for u in sites if d[u] == 0))
    return facets


def layers(edges, start, removed=frozenset()):
    levels, todo = {start: 0}, [start]
    for u in todo:
        for side in edges:
            if u in side:
                for v in side:
                    if v not in removed and v not in levels:
                        levels[v] = levels[u] + 1
                        todo.append(v)
    return levels


def check_graph(edges):
    for s in vertices:
        d = layers(edges, s)
        assert max(d.values()) == 3
        blue = {u for u in vertices if d[u] == 3}
        assert any(side <= blue for side in edges)
        if s == "p":
            assert blue == {"x", "y"}


def cone(apex, faces):
    mesh = {
        i: frozenset((apex, *f)) for i, f in enumerate(faces)
        if apex not in f and (apex != "q" or i != 0)
    }
    volumes = [abs(det(*cell)) for cell in mesh.values()]
    assert all(volumes)
    print("Apex", apex, "cells", len(mesh), "six times volume", sum(volumes))
    return mesh


def path(mesh, start, end=None):
    """Exhaust all simple paths from start. When end is absent require closure."""
    adjacent = {u: [v for v in mesh if len(mesh[u] & mesh[v]) == 3] for u in mesh}
    visits = 0
    order, used = [], set()

    def dfs(u):
        nonlocal visits
        visits += 1
        used.add(u)
        order.append(u)
        if len(order) == len(mesh):
            if (start in adjacent[u]) if end is None else (u == end):
                return True
        elif u != end:
            for v in adjacent[u]:
                if v not in used and dfs(v):
                    return True
        order.pop()
        used.remove(u)
        return False

    if not dfs(start):
        print("No route from", start, "to", end, "after", visits, "prefixes")
        return None
    assert set(order) == set(mesh) and len(order) == len(mesh)
    assert all(len(mesh[u] & mesh[v]) == 3 for u, v in zip(order, order[1:]))
    if end is None:
        assert len(mesh[order[0]] & mesh[order[-1]]) == 3
    else:
        assert order[0] == start and order[-1] == end
    print(*order)
    return order


points = {"p": (0, 0, 11), "x": (0, 2, -5), "y": (0, -2, -5)}
green = [(7, 0), (4, 5), (-2, 7), (-6, 3), (-6, -3), (-2, -7), (4, -5)]
red = [(6, -3), (6, 3), (2, 7), (-4, 5), (-7, 0), (-4, -5), (2, -7)]
g = [f"g{i}" for i in range(7)]
r = [f"r{i}" for i in range(7)]
tri = []
for i in range(7):
    points[g[i]], points[r[i]] = (*green[i], 5), (*red[i], 0)
    j = (i + 1) % 7
    tri.extend([
        ("p", g[i], g[j]), (g[i], g[j], r[j]),
        (r[i], r[j], g[i]), ("x" if i < 4 else "y", r[i], r[j]),
    ])
tri.extend([("x", "y", "r0"), ("x", "y", "r4")])
vertices = tuple(points)
quad = frozenset(("x", "r1", "r0", "y"))
faces = {frozenset(f) for i, f in enumerate(tri) if i not in (3, 28)} | {quad}
assert len(vertices) == 17 and len(faces) == 29 and hull(vertices) == faces
edges = {a & b for a, b in combinations(faces, 2) if len(a & b) == 2}
assert len(edges) == 44
assert {v for edge in edges for v in edge} == set(vertices)
for four in combinations(vertices, 4):
    p = next(u for u in vertices if u not in four)
    assert len(layers(edges, p, four)) == 13
print("All", comb(len(vertices), 4), "four-site deletions preserve connectivity")
check_graph(edges)
for pair in (("x", "r0"), ("y", "r1")):
    assert frozenset(pair) not in edges
    check_graph(edges | {frozenset(pair)})
base = cone("r2", tri)
assert len(base) == 25 and path(base, 1, 28)
points["q"] = (4, 2, 7)
opening = frozenset(tri[0])
new = {frozenset(("q", *side)) for side in combinations(opening, 2)}
assert hull(tuple(points)) == (faces - {opening}) | new
for f in faces:
    a, b, c = sorted(f)[:3]
    other = next(v for v in vertices if v not in f)
    product = det(a, b, c, "q") * det(a, b, c, other)
    assert product < 0 if f == opening else product > 0
marked = cone("q", tri)
assert len(marked) == 29
ports = [("q", "p", "g0"), ("q", "p", "g1"), ("q", "g0", "g1")]
owners = []
for port in ports:
    (owner,) = [i for i in marked if set(port) <= marked[i]]
    owners.append(owner)
assert owners == [24, 4, 1]
for i, j in combinations(owners, 2):
    assert path(marked, i, j)
assert path(marked, 1) is None
tri[3], tri[28] = ("x", "r1", "y"), ("y", "r0", "r1")
switched = cone("q", tri)
assert path(switched, 1)
