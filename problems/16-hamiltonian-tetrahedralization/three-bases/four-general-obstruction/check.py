"""Exact arithmetic and exhaustive graph searches for the four-base example."""
import json
from functools import lru_cache
from itertools import combinations
from pathlib import Path


def orient(a, b, c, d):
    x, y, z = ([q-p for p, q in zip(a, t)] for t in (b, c, d))
    return sum(x[i] * (y[(i+1)%3]*z[(i+2)%3] - y[(i+2)%3]*z[(i+1)%3])
               for i in range(3))


def check_facets(points, facets):
    actual = set()
    n = len(points)
    for a, b, c in combinations(range(n), 3):
        signs = [orient(points[a], points[b], points[c], x) for x in points]
        if min(signs) == 0 < max(signs) or min(signs) < max(signs) == 0:
            actual.add(frozenset(i for i, h in enumerate(signs) if h == 0))
    assert actual == set(map(frozenset, facets))
    # Strict supporting sides on each listed polygon certify both cyclic order
    # and extremality of its corners, even when four or more points are coplanar.
    for f in facets:
        outside = next(i for i in range(n) if i not in f)
        for a, b in zip(f, f[1:] + f[:1]):
            signs = [orient(points[a], points[b], points[c], points[outside])
                     for c in f if c not in (a,b)]
            assert min(signs) > 0 or max(signs) < 0
    assert sorted(v for f in facets[:4] for v in f) == list(range(n))
    assert all(len(set().union(*faces)) < n for faces in combinations(facets, 3))


def facet_graph(facets):
    return [
        {j for j, g in enumerate(facets) if i != j and len(set(f) & set(g)) == 2}
        for i, f in enumerate(facets)
    ]


def check_junctions(adj):
    expected = [set() for _ in adj]
    def join(i, j):
        expected[i].add(j)
        expected[j].add(i)
    # Junction labels 4..7 miss the bases 0..3, respectively. Each entry is
    # the list of bases on which that junction advances.
    for j, contact in enumerate(((3,), (2,3), (1,3), (1,2))):
        for b in contact:
            join(4+j, b)
    fresh = 8
    for (u,v), labels in zip(combinations(range(4), 2),
                             ((), (), (), (0,), (0,2,0), (0,1,0))):
        last = 4+u
        for b in labels:
            join(last, fresh)
            join(b, fresh)
            last = fresh
            fresh += 1
        join(last, 4+v)
    assert expected == adj


def mixed_witness(adj, hub):
    """Partition all exterior nodes into simple paths between distinct hub edges."""
    ports = set(adj[hub])
    @lru_cache(None)
    def extend(head, remaining, can_end):
        if can_end and head in ports:
            if remaining == 0:
                return True
            for start in ports:
                if remaining & (1 << start) and extend(start, remaining ^ (1 << start), False):
                    return True
        return any(extend(nxt, remaining ^ (1 << nxt), True)
                   for nxt in adj[head] if remaining & (1 << nxt))
    all_other = ((1 << len(adj))-1) ^ (1 << hub)
    return any(extend(start, all_other ^ (1 << start), False) for start in ports)


def whole_facet_path(adj, live):
    @lru_cache(None)
    def extend(head, remaining):
        return not remaining or any(extend(nxt, remaining ^ (1 << nxt))
                                    for nxt in adj[head] if remaining & (1 << nxt))
    mask = sum(1 << f for f in live)
    return any(extend(f, mask ^ (1 << f)) for f in live)


def triangulations(polygon):
    if len(polygon) < 3:
        return [frozenset()]
    return [left | right | {frozenset((polygon[0], polygon[j], polygon[-1]))}
            for j in range(1,len(polygon)-1)
            for left in triangulations(polygon[:j+1])
            for right in triangulations(polygon[j:])]


def check_mesh(points, facets, cells):
    apex = 0
    assert set.intersection(*map(set, cells)) == {apex}
    groups = {f: set() for f in range(len(facets)) if apex not in facets[f]}
    assert len(cells) == len(set(map(frozenset, cells))) == 16
    for t in cells:
        base = frozenset(t) - {apex}
        assert len(base) == 3 and orient(*(points[v] for v in t)) != 0
        owner, = (f for f in groups if base <= set(facets[f]))
        groups[owner].add(base)
    for f, triangles in groups.items():
        assert triangles in triangulations(facets[f])
    assert all(len(set(x) & set(y)) == 3 for x, y in zip(cells, cells[1:]))


if __name__ == "__main__":
    data = json.loads(Path(__file__).with_name("four-bases.json").read_text())
    points, facets = data["points"], data["facets"]
    check_facets(points, facets)
    graph = facet_graph(facets)
    check_junctions(graph)
    independent = {1,2,4,8,9,11,12,14}
    assert all(not (graph[i] & independent) for i in independent)
    assert max(map(len,graph)) == 5 and graph[3] & independent == {4}
    assert not any(mixed_witness(graph, q) for q in range(len(facets)))
    assert not any(whole_facet_path(graph, [f for f, verts in enumerate(facets) if v not in verts])
                   for v in range(len(points)))
    degrees = [sum(v in face for face in facets) for v in range(len(points))]
    assert [i for i,d in enumerate(degrees) if d == 3] == [12,13]
    check_mesh(points, facets, data["tetrahedra_in_path_order"])
    print("14 extreme vertices, 15 true facets, no three-facet cover.")
    print("0/15 one-hub exterior covers; 0/14 whole-facet antistar paths.")
    print("16 positive-volume cells form a Hamiltonian cone at vertex 0.")
