"""Independent deletion check on the eight-vertex moment fan.

Each interior hull uses a fixed reference filling. Its facets are
triangles, so every compatible exterior filling occurs with this choice.
"""
from collections import defaultdict
from itertools import combinations

from audit import Fan
from geometry import simplex

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def surface(cells):
    owners = defaultdict(list)
    for j, t in enumerate(cells):
        for f in combinations(t, 3):
            owners[f].append(j)
    return owners, {f for f, v in owners.items() if len(v) == 1}


def assignments(fan, inner, outside):
    """All acyclic degree-two local extensions with distinct base contacts."""
    _, new = surface(inner)
    at, wall = surface(outside)
    assert wall == new ^ fan.outside
    links = []
    for f, (a, b) in ((f, o) for f, o in at.items() if len(o) == 2):
        links.append((a, b))
    for f in new - fan.outside:
        i, = at[f]
        links.append((i, f))

    fixed = []
    spent = set()

    def owner(f):
        if f in new:
            return f
        i, = at[f]
        return i

    for j, pair in enumerate([fan.ends, fan.wall[3]]):
        a, b = map(owner, pair)
        if a == b:
            if j == 0:
                return
            # Allow the cancellation by making both exterior marks inactive.
            spent.add(a)
        else:
            fixed.append((a, b))
    n = len(outside)
    degree = [0] * n
    left = [0] * n
    chosen = []

    def update(seq, e, delta):
        for v in e:
            if isinstance(v, int):
                seq[v] += delta

    for e in fixed:
        update(degree, e, 1)
    for e in links:
        update(left, e, 1)

    def recurse(j):
        if any(x > 2 or x + y < 2 for x, y in zip(degree, left)):
            return
        if j < len(links):
            e = links[j]
            update(left, e, -1)
            yield from recurse(j + 1)
            chosen.append(e)
            update(degree, e, 1)
            yield from recurse(j + 1)
            chosen.pop()
            update(degree, e, -1)
            update(left, e, 1)
            return
        graph = defaultdict(list)
        for i, (a, b) in enumerate(fixed + chosen):
            graph[a].append((b, i))
            graph[b].append((a, i))
        seen = set()
        price = 0
        for f in graph:
            if f in seen or isinstance(f, int):
                continue
            assert f in new and len(graph[f]) == 1
            edge_id = None
            v = f
            prior_path = False
            while True:
                assert v not in seen
                seen.add(v)
                prior_path |= v in spent
                moves = [entry for entry in graph[v] if entry[1] != edge_id]
                if not moves:
                    break
                (v, edge_id), = moves
                if edge_id < len(fixed):
                    prior_path = True
            assert v in new
            price += 2
            # Optimistically grant zero penalty to every adjacent pair
            # made exclusively of new cells, even if it is long.
            if prior_path and len(set(f) & set(v)) == 2:
                if {f, v} == set(fan.wall[3]) and f in fan.outside and v in fan.outside:
                    continue  # original intact fresh pair
                price += 2
        if len(seen) == len(graph):
            yield price

    yield from recurse(0)


def run():
    m = 5
    f = Fan(m, planar=False)
    meshes = list(map(frozenset, f.lists()))
    checked = hypotheses = solutions = 0
    order = [f.a, *range(m + 1), f.b]
    for r in range(4, len(order)):
        for kept in combinations(order, r):
            inner = frozenset(simplex(kept[0], kept[-1], x, y)
                              for x, y in zip(kept[1:-1], kept[2:-1]))
            count = 0
            for mesh in meshes:
                if not inner <= mesh:
                    continue
                count += 1
                for price in assignments(f, inner, sorted(mesh - inner)):
                    assert f.a in kept and f.b in kept
                    assert price > r - 2
                    solutions += 1
            assert count
            checked += count
            hypotheses += 1
    print("Proper inner hulls, exterior fillings, path assignments", hypotheses, checked, solutions)


if __name__ == "__main__":
    run()
