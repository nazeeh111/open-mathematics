"""Finite check of the two-tree theorem on eight small labelled spheres.

Run python3 -B check-rows.py with Python 3.10 or newer.
The search uses only triangle incidences. Its goal is a cycle with every
specified property, including the turn forced by the opening.
"""

from collections import Counter
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Use Python without -O. The replay needs assertions.")


def sides(t):
    return [frozenset(e) for e in combinations(sorted(t), 2)]


def component(nodes, edges):
    """One connected component of the graph induced on a nonempty set."""
    reached = {min(nodes)}
    for _ in nodes:
        reached.update(*(e & nodes for e in edges if e & reached))
    return reached


def tree(nodes, edges):
    return component(nodes, edges) == nodes and sum(e <= nodes for e in edges) == len(nodes)-1


def has_cycle(graph, dual, opening, required, rows, unprotected):
    """Try every simple path through the two forced neighbors of the opening."""
    def accepted(visited):
        if not required <= visited:
            return False
        for row in rows:
            if row & visited and not row <= visited:
                return False
            if not (row & visited) and any(not graph[i] <= row | visited for i in row):
                return False
        return all(dual[i] <= visited for i in unprotected - visited)

    first, last = graph[opening]

    def search(v, visited):
        if v == last:
            return accepted(visited)
        return any(search(w, visited | {w}) for w in graph[v] - visited)

    return search(first, {opening, first})


def check(triangles):
    """Enumerate ordered trees, then every triangle with two corners in X."""
    sites = set().union(*triangles)
    assert sites == set(range(len(sites)))
    edges = {e for t in triangles for e in sides(t)}
    dual = {i: {j for j, u in enumerate(triangles) if len(t & u) == 2}
            for i, t in enumerate(triangles)}
    links = {v: {t - {v} for t in triangles if v in t} for v in sites}
    assert len(edges) == 3*len(sites)-6
    assert all(len(adj) == 3 for adj in dual.values())

    # A nonfacial triple cuts the sphere into two disks. Save one shore.
    separating = {}
    for t in map(frozenset, combinations(sites, 3)):
        if set(sides(t)) <= edges and t not in triangles:
            rest = sites-t
            shore = component(rest, edges)
            assert shore < rest and component(rest-shore, edges) == rest-shore
            separating[t] = shore

    counts = Counter()
    for colors in product("XYU", repeat=len(sites)):
        X, Y, U = ({i for i in sites if colors[i] == color} for color in "XYU")
        if len(X) < 2 or not Y or not tree(X, edges) or not tree(Y, edges):
            continue
        cuts = [shore for t, shore in separating.items() if t <= U]
        if any(bool(shore & X) == bool(shore & Y) for shore in cuts):
            continue
        # A connected subset of a link cycle is a consecutive block.
        rows = []
        eligible = True
        for u, K in product(U, (X, Y)):
            near = {v for v in K if frozenset((u, v)) in edges}
            if near and component(near, links[u]) != near:
                eligible = False
                break
            row = {i for i, t in enumerate(triangles) if u in t and len(t & K) == 2}
            if row:
                rows.append(row)
        if not eligible:
            continue

        def internal(e):
            return e <= X or e <= Y

        graph = {i: {j for j in dual[i] if not internal(triangles[j] & triangles[i])}
                 for i in dual}
        required = {i for i, t in enumerate(triangles) if (t & X and t & Y) or len(t & U) == 2}
        unprotected = {i for i, t in enumerate(triangles) if t <= U}
        for opening, t in enumerate(triangles):
            if len(t & X) != 2:
                continue
            assert has_cycle(graph, dual, opening, required, rows, unprotected), (X, Y, opening)
            counts["turns"] += 1
            counts["separating_in_U"] += bool(cuts)
            counts["nonfacial"] += bool(separating)
            counts["long_row"] += any(len(row) > 1 for row in rows)
    return counts


def bipyramid(m):
    return [frozenset((i, (i+1) % m, u)) for i in range(m) for u in (m, m+1)]


def stack(triangles, face):
    site = max(set().union(*triangles)) + 1
    return ([t for i, t in enumerate(triangles) if i != face]
            + [e | {site} for e in sides(triangles[face])])


spheres = [
    list(map(frozenset, combinations(range(4), 3))),
    bipyramid(3), bipyramid(4), bipyramid(5),
    stack(bipyramid(3), 0), stack(bipyramid(4), 0),
    stack(stack(bipyramid(3), 0), 3), stack(stack(bipyramid(3), 0), 0),
]
total = Counter()
for triangles in spheres:
    total.update(check(triangles))
assert total == {"turns": 5022, "separating_in_U": 58, "nonfacial": 3360, "long_row": 2332}
print("Two-tree cycles verified on eight labelled spheres.", dict(total))
