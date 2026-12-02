"""Construct an ordered vertex tetrahedralization at an apex with a short rim.

Input is a convex 3-polytope's cyclic facet lists, with integer vertex labels.
"""

import json
from argparse import ArgumentParser
from collections import defaultdict, deque
from itertools import combinations
from pathlib import Path

from cone import assemble, color_rim, disk_at, incidence, require


def girth_bound(owners):
    """Return 3, 4, or 5, the last denoting girth at least five."""
    graph = defaultdict(set)
    for u, v in owners:
        graph[u].add(v)
        graph[v].add(u)
    if any(graph[u] & graph[v] for u, v in owners):
        return 3
    # A pair of vertices is opposite on a four-cycle iff it occurs as
    # neighbors of two different middle vertices.
    pairs = set()
    for neighbors in graph.values():
        for pair in combinations(sorted(neighbors), 2):
            if pair in pairs:
                return 4
            pairs.add(pair)
    return 5


def peel(rim, neighbors):
    interior = set(neighbors) - rim
    degree = {v: len(neighbors[v]) for v in interior}
    queue = deque(sorted(v for v in interior if degree[v] <= 3))
    order = []
    while queue:
        v = queue.popleft()
        interior.remove(v)
        order.append(v)
        for w in sorted(neighbors[v] & interior):
            degree[w] -= 1
            if degree[w] == 3:
                queue.append(w)
    return order, interior


def try_apex(facets, owners, incident, apex, length, g):
    disk, rim_edges, rim, neighbors = disk_at(facets, owners, incident, apex)
    require(len(rim) == length, "inconsistent disk rim")
    order, core = peel(rim, neighbors)
    chords = {e for e in owners if set(e) <= rim} - set(rim_edges)
    if core:
        if len(core) != 1 or chords:
            return None
        red = {min(rim)}
    else:
        red = color_rim(rim_edges, chords)
        if red is None:
            return None
    color = {v: int(v in red) for v in rim}
    color.update({v: 1 for v in core})
    for v in reversed(order):
        previous = [color[w] for w in neighbors[v] if w in color]
        require(len(previous) <= 3, "invalid peeling order")
        color[v] = int(previous.count(1) <= 1)
    return {**assemble(apex, disk, rim_edges, color), "girth_lower_bound": g,
            "rim_length": len(rim), "rim_chords": len(chords), "core_size": len(core)}


def girth_mesh(facets, apex=None):
    owners, incident = incidence(facets)
    g = girth_bound(owners)
    require(g >= 4, "a triangle-free polytope skeleton is required")
    # On a hull without facial squares, the small-rim witness may lie on
    # one side of a separating square. Peeling the full disk tests it directly.
    limit = 13 if min(map(len, facets)) >= 5 else 9
    lengths = {v: sum(len(facets[f]) - 2 for f in ids) for v, ids in incident.items()}
    allow_long_rim = apex is not None or sum(len(f) > 5 for f in facets) <= 2
    candidates = sorted(lengths, key=lambda v: (lengths[v], v)) if apex is None else [apex]
    for v in candidates:
        if v in lengths and (lengths[v] <= limit or allow_long_rim):
            result = try_apex(facets, owners, incident, v, lengths[v], g)
            if result is not None:
                return result
    raise ValueError("no candidate apex with the required peeling and rim coloring")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--apex", type=int)
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    mesh = girth_mesh(data["facets"] if isinstance(data, dict) else data, args.apex)
    print(json.dumps(mesh, indent=2))
