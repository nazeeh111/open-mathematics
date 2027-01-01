"""A 44-vertex convex polytope of true graph radius four."""

from itertools import combinations


def rotate(v, i, z):
    a, b = v
    for _ in range(i):
        a, b = -b, a + b
    return a, b, z


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def det(a, b, c, d):
    u, v, w = [tuple(x - y for x, y in zip(P[s], P[a])) for s in (b, c, d)]
    return sum(
        u[i] * (v[i - 2] * w[i - 1] - v[i - 1] * w[i - 2])
        for i in range(3)
    )


def hull():
    result = set()
    for face in combinations(P, 3):
        a, b, c = (P[t] for t in face)
        i, j, k = (b[u] - a[u] for u in range(3))
        l, m, n = (c[u] - a[u] for u in range(3))
        f, g, h = j*n-k*m, k*l-i*n, i*m-j*l
        q = f*a[0] + g*a[1] + h*a[2]
        values = {t: f*x+g*y+h*z-q for t, (x, y, z) in P.items()}
        if min(values.values()) < 0 < max(values.values()):
            continue
        assert any(values.values())
        result.add(frozenset(v for v in P if values[v] == 0))
    return result


def bfs(start, edges):
    d, todo = {start: 0}, [start]
    for u in todo:
        for edge in edges:
            if u in edge:
                for v in edge:
                    if v not in d:
                        d[v] = d[u] + 1
                        todo.append(v)
    assert len(d) == len(P)
    return d


def five_connected(edges):
    bit = {u: 1 << i for i, u in enumerate(P)}
    neighbors = []
    for u in P:
        neighbors.append(sum(bit[v] for v in P if {u, v} in edges))
    count = 0
    for gone in combinations(bit.values(), 4):
        unseen = (1 << len(P)) - 1 - sum(gone)
        active = unseen & -unseen
        unseen ^= active
        while active:
            i = active & -active
            new = neighbors[i.bit_length() - 1] & unseen
            active = (active ^ i) | new
            unseen ^= new
        assert unseen == 0
        count += 1
    return count


P = {"p": (0, 0, 15), "x": (0, 0, -10)}
faces, tri = set(), []
r = [f"r{i}" for i in range(18)]
g = [f"g{i}" for i in range(18)]
y = [f"y{i}" for i in range(6)]
for i in range(6):
    P[y[i]] = rotate((4, 4), i, -5)
    faces.add(frozenset(("x", y[i - 1], r[3 * i], y[i])))
    tri.extend([("x", y[i - 1], r[3 * i]), ("x", r[3 * i], y[i])])
    for j in range(3):
        k = 3 * i + j
        h = (k + 1) % 18
        P[r[k]] = rotate([(12, 0), (9, 5), (5, 9)][j], i, 0)
        P[g[k]] = rotate([(11, 2), (7, 7), (2, 11)][j], i, 7)
        t = [
            ("p", g[k], g[h]), (g[k], g[h], r[h]),
            (r[k], r[h], g[k]), (y[i], r[k], r[h]),
        ]
        faces.update(map(frozenset, t))
        tri.extend(t)
assert len(P) == 44 and len(faces) == 78 and hull() == faces
edges = {a & b for a, b in combinations(faces, 2) if len(a & b) == 2}
assert len(edges) == 120
assert five_connected(edges) == 135751
assert all(len(f) == 3 for f in faces if "r1" in f)
for i in range(6):
    assert {"x", r[3*i]} not in edges
    assert {y[i-1], y[i]} not in edges
assert {max(bfs(v, edges).values()) for v in P} == {4}
blue = set(y) | {"x"}
for diagonals, depth in ((False, 4), (True, 3)):
    graph = set(edges)
    if diagonals:
        graph.update(frozenset(("x", r[3 * i])) for i in range(6))
    d = bfs("p", graph)
    assert d["x"] == depth and {a for a in P if d[a] >= 3} == blue
    assert {e for e in graph if e <= blue} == {frozenset(("x", u)) for u in y}

cells = {
    i: frozenset(("r1", *t)) for i, t in enumerate(tri) if "r1" not in t
}
route = [
    1, 0, 71, 70, 57, 56, 43, 42, 29, 28, 15, 14, 13, 12, 7, 6, 2, 80, 81,
    82, 83, 79, 75, 74, 67, 68, 69, 65, 61, 60, 53, 54, 55, 51, 47, 46,
    39, 40, 41, 37, 33, 32, 25, 26, 27, 23, 19, 18, 11, 10, 16, 17, 22,
    21, 20, 24, 30, 31, 36, 35, 34, 38, 44, 45, 50, 49, 48, 52, 58, 59,
    64, 63, 62, 66, 72, 73, 78, 77, 76,
]
assert len(cells) == len(route) == 79 and set(cells) == set(route)
assert all(len(cells[i] & cells[j]) == 3 for i, j in zip(route, route[1:]))
volumes = [abs(det(*t)) for t in cells.values()]
assert all(volumes)
assert sum(volumes) == 41568 and min(volumes) == 14
print("Facets", len(faces), "edges", len(edges), "cells", len(cells))
print("Six times volume", sum(volumes), "smallest six times cell volume", min(volumes))
