"""A marked flat boundary sector on the seventeen-site example of blue-forests.

The coordinate data are the original example. This checks a different apex.
The example admits the actual path after a single artificial end is removed.
"""

from itertools import combinations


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


def volume(a, b, c, d):
    u, v, w = [tuple(x - y for x, y in zip(points[t], points[a])) for t in [b, c, d]]
    return sum(u[j] * (v[j - 2] * w[j - 1] - v[j - 1] * w[j - 2]) for j in range(3))


def check_hull():
    faces = set()
    for f in combinations(points, 3):
        values = {k: volume(*f, k) for k in points}
        assert any(values.values())
        if min(values.values()) < 0 < max(values.values()):
            continue
        faces.add(frozenset(k for k in points if not values[k]))
    square = frozenset(("y", "r0", "r1", "x"))
    assert faces == {frozenset(t) for i, t in enumerate(tri)
                     if i not in (3, 28)} | {square}
    assert all(len(f) == 3 for f in faces if "y" in f and f != square)
    assert sum("y" in f for f in faces) == 5
    edges = {u & v for u, v in combinations(faces, 2) if len(u & v) == 2}
    assert len(edges) == 44
    for f in combinations(points, 4):
        keep = points.keys() - set(f)
        reached = {min(keep)}
        while True:
            add = {v for edge in edges if reached & edge for v in edge if v in keep}
            if add <= reached:
                break
            reached |= add
        assert reached == keep
    return faces


def orders(nodes, start, end):
    adj = {i: [j for j in nodes if i != j and len(nodes[i] & nodes[j]) == 2]
           for i in nodes}

    def visit(path, used):
        v = path[-1]
        if v == end:
            return path if len(path) == len(nodes) else None
        for w in adj[v]:
            if w not in used:
                row = visit(path + [w], used | {w})
                if row:
                    return row
        return None

    return visit([start], {start})


def main():
    faces = check_hull()
    node = {i: frozenset(t) for i, t in enumerate(tri) if "y" not in t}
    assert len(node) == 25
    outer = [frozenset(t) - {"y"} for t in tri if "y" in t]
    assert len(outer) == 5
    ab = frozenset({"x", "r0"})
    assert ab in outer
    ghost, = [i for i, t in node.items() if not volume("y", *t)]
    assert ghost == 3 and ab < node[ghost]
    assert set(node.values()) - {node[ghost]} == {f for f in faces if "y" not in f}
    mesh = {i: t | {"y"} for i, t in node.items() if i != ghost}
    assert all(volume(*t) for t in mesh.values())
    assert sum(abs(volume(*t)) for t in mesh.values()) == 7014
    count = 0
    for port in outer:
        if port == ab:
            continue
        end, = [i for i, t in node.items() if port <= t]
        p = orders(node, ghost, end)
        if p:
            count += 1
            order = p[1:]
            assert len(order) == len(mesh) and set(order) == set(mesh)
            assert all(len(mesh[u] & mesh[v]) == 3 for u, v in zip(order, order[1:]))
            assert port | {"y"} in faces and port <= mesh[order[-1]]
            print("Remaining terminal", sorted(port), "cells", len(order), *order)
    print("Direct endpoint orders", count)
    assert count == 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run with assertions enabled.")
    main()
