"""Construct Hamiltonian cones when sparse exceptional vertices induce a forest."""
from argparse import ArgumentParser
from fractions import Fraction
from json import dumps, loads
from math import lcm
from pathlib import Path
from runpy import run_path

from cone import assemble, disk_at, incidence, require


def forest_order(vertices, adjacent, root):
    """Parent-before-child order, rejecting any cycle in this component."""
    parent = {root: None}
    order = [root]
    for v in order:
        for w in sorted(adjacent[v] & vertices):
            if w == parent[v]:
                continue
            require(w not in parent, "high vertices must induce a forest")
            parent[w] = v
            order.append(w)
    return order, parent


def sparse_forest(facets):
    owners, incident = incidence(facets)
    high = {v for v in incident if len(incident[v]) > 3}
    adjacent = {v: {w for e in owners if v in e for w in e if w != v} for v in high}
    remaining = high.copy()
    while remaining:
        order, _ = forest_order(remaining, adjacent, min(remaining))
        remaining.difference_update(order)
    require(all(len(adjacent[v].intersection(face)) <= 1 for v in high for face in facets
                if v not in face), "facet contains two neighbors of a missing high vertex")

    for apex in sorted(set(incident) - high):
        disk, rim_edges, rim, neighbors = disk_at(facets, owners, incident, apex)
        chords = [e for e in owners if set(e) <= rim and e not in rim_edges]
        for face in sorted(incident[apex]):
            red = set(facets[face])
            if any((x in red) == (y in red) for x, y in chords):
                continue
            color = {v: int(v in red) for v in rim}
            remaining = high - rim
            while remaining:
                order, parent = forest_order(remaining, adjacent, min(remaining))
                blue = {v: len(neighbors[v] & (rim - red)) for v in order}
                pivotal = [v for v in order if blue[v] >= 2 and neighbors[v] & rim & red]
                require(len(pivotal) <= 1, "two pivotal vertices in one interior tree")
                if pivotal and pivotal[0] != order[0]:
                    order, parent = forest_order(remaining, adjacent, pivotal[0])
                for v in order:
                    if blue[v] >= 2:
                        shade = 1
                    elif parent[v] is None:
                        shade = 0
                    else:
                        shade = 1 - color[parent[v]]
                    require(sum(color.get(w) == shade for w in neighbors[v]) <= 1,
                            "unavailable high-vertex color")
                    color[v] = shade
                remaining.difference_update(order)
            for v in sorted(neighbors.keys() - color.keys()):
                shade = int(sum(color.get(u) == 1 for u in neighbors[v]) <= 1)
                require(sum(color.get(u) == shade for u in neighbors[v]) <= 1,
                        "uncolored vertex was not simple")
                color[v] = shade
            return {**assemble(apex, disk, rim_edges, color), "high": sorted(high)}
    raise AssertionError("missing simple apex and rim coloring")


def fixture(keep):
    # Partially truncate a hexagonal bipyramid. At each omitted vertex use
    # a plane one quarter below the unique maximum of its supporting form.
    base = [(2,0,0), (1,2,0), (-1,2,0), (-2,0,0), (-1,-2,0), (1,-2,0),
            (0,0,3), (0,0,-3)]
    points = []
    for v, a in enumerate(base):
        if v in keep:
            points.append(tuple(map(Fraction, a)))
            continue
        nbrs = [(v-1) % 6, (v+1) % 6, 6, 7] if v < 6 else range(6)
        support = sum(x*x for x in a)
        for w in nbrs:
            b = base[w]
            drop = support - sum(x*y for x, y in zip(a, b))
            t = Fraction(1, 4*drop)
            assert 0 < t < Fraction(1, 2)
            points.append(tuple(x + t*(y-x) for x, y in zip(a, b)))
    scale = lcm(*(x.denominator for p in points for x in p))
    return [tuple(int(x*scale) for x in p) for p in points]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path,
                        help="cyclic facet lists or an object containing facets; default checks the fixture")
    options = parser.parse_args()
    if options.input:
        item = loads(options.input.read_text())
        print(dumps(sparse_forest(item["facets"] if isinstance(item, dict) else item)))
    else:
        checks = run_path(str(Path(__file__).with_name("two-high-check.py")))
        for keep, edge_count in [({0, 1, 3}, 1), ({0, 1, 2}, 2)]:
            points = fixture(keep)
            facets = checks["hull_facets"](points)
            result = sparse_forest(facets)
            owners, incident = incidence(facets)
            high = set(result["high"])
            edges = sum(set(e) <= high for e in owners)
            assert len(high) == 3 and edges == edge_count
            assert 12 + 2*sum(len(incident[v]) - 3 for v in high) > 4*edges
            count = checks["validate"](facets, result, points)
            print(f"{len(points)} vertices, three high vertices, {edges} high-high edges, {count} tetrahedra")
