"""Enumerate vertex tetrahedralizations supported by a fixed pair of nonadjacent poles.

Input coordinates are exact integers or rationals. The hull must be simplicial
and every input point must be a hull vertex. Labels are zero-based indices.
"""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache, cmp_to_key
from itertools import combinations, product
import json
from math import lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "obstruction"))
from enumerate import complex_data, orient, path_in_dual, triangulations


def cross3(u, v):
    return tuple(u[(i + 1) % 3] * v[(i + 2) % 3] -
                 u[(i + 2) % 3] * v[(i + 1) % 3] for i in range(3))


def difference(u, v):
    return tuple(x - y for x, y in zip(u, v))


def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def cross2(u, v):
    return u[0] * v[1] - u[1] * v[0]


def ccw(u, v, w):
    return cross2(difference(v, u), difference(w, u))


def cyclic_edges(cycle):
    return zip(cycle, cycle[1:] + cycle[:1])


def edge(u, v):
    return (min(u, v), max(u, v))


def hull_facets(points):
    """Return outward-oriented facets after validating the input assumptions."""
    facets = []
    has_volume = False
    for i, j, k in combinations(range(len(points)), 3):
        base = (points[i], points[j], points[k])
        signs = [orient(*base, p) for p in points]
        positive, negative = max(signs) > 0, min(signs) < 0
        has_volume |= positive or negative
        if positive == negative:
            continue
        if signs.count(0) != 3:
            raise ValueError("expected a simplicial hull")
        facets.append((i, k, j) if positive else (i, j, k))
    if not has_volume:
        raise ValueError("expected full affine dimension three")
    if len({v for facet in facets for v in facet}) != len(points):
        raise ValueError("points must be distinct hull vertices")
    return facets


def projection(points, a, b):
    """Use integral transverse axes with orientation normal toward b."""
    axis = difference(points[b], points[a])
    scale = lcm(*(x.denominator for x in axis))
    axis = tuple(int(x * scale) for x in axis)
    basis = next(e for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)) if any(cross3(e, axis)))
    x_axis = cross3(basis, axis)
    y_axis = cross3(axis, x_axis)
    return {i: (dot(x_axis, difference(p, points[a])), dot(y_axis, difference(p, points[a])))
            for i, p in enumerate(points) if i not in (a, b)}


def angular_order(projected):
    def half(p):
        return p[1] < 0 or (p[1] == 0 and p[0] < 0)

    def compare(i, j):
        u, v = projected[i], projected[j]
        if half(u) != half(v):
            return 1 if half(u) else -1
        area = cross2(u, v)
        return (area < 0) - (area > 0)

    return sorted(projected, key=cmp_to_key(compare))


def rims(projected, hull_edges):
    # A radial hull edge ij puts the poles on the same side of ij in
    # their common plane, so no separating triangle can contain ij.
    # Nor can such an edge support a nondegenerate bridge abij.
    labels = angular_order(projected)
    position = {v: k for k, v in enumerate(labels)}
    forward = {v: [] for v in labels}
    for i, j in hull_edges:
        if i not in position or j not in position:
            continue
        if position[i] > position[j]:
            i, j = j, i
        if cross2(projected[i], projected[j]) > 0:
            forward[i].append(j)

    def extend(path):
        first, last = path[0], path[-1]
        if (len(path) >= 3 and edge(first, last) in hull_edges
                and cross2(projected[last], projected[first]) > 0):
            yield tuple(path)
        for following in forward[last]:
            path.append(following)
            yield from extend(path)
            path.pop()

    for first in labels:
        yield from extend([first])


def split_facets(facets, incidence, rim, a, b):
    """Flood the two exterior disks and check their oriented rim."""
    rim_edges = {edge(i, j) for i, j in cyclic_edges(rim)}
    seed = next(f for f in facets if a in f)
    from_a = {seed}
    frontier = [seed]
    while frontier:
        f = frontier.pop()
        for i, j in cyclic_edges(f):
            key = edge(i, j)
            if key in rim_edges:
                continue
            for g in incidence[key]:
                if g not in from_a:
                    from_a.add(g)
                    frontier.append(g)
    from_b = set(facets) - from_a
    if any(b in f for f in from_a) or any(a in f for f in from_b):
        return None
    boundary = {(i, j) for f in from_a for i, j in cyclic_edges(f) if edge(i, j) in rim_edges}
    if boundary != {(j, i) for i, j in cyclic_edges(rim)}:
        return None
    return from_a, from_b


def tetrahedralizations(points, a, b):
    """Yield tuples of sorted tetrahedra with every tetrahedron meeting {a,b}."""
    if a == b or not all(0 <= v < len(points) for v in (a, b)):
        raise ValueError("expected two distinct pole labels in range")
    facets = hull_facets(points)
    if any(a in f and b in f for f in facets):
        raise ValueError("poles must be nonadjacent on the hull")
    projected = projection(points, a, b)
    if (0, 0) in projected.values():
        raise ValueError("every point on the pole line must be one of the two extreme poles")
    incidence = defaultdict(list)
    for facet in facets:
        for i, j in cyclic_edges(facet):
            incidence[edge(i, j)].append(facet)

    @cache
    def separates(i, j, k):
        triangle = (points[i], points[j], points[k])
        return (ccw(projected[i], projected[j], projected[k]) > 0 and
                orient(*triangle, points[a]) < 0 < orient(*triangle, points[b]))

    @cache
    def polygon(vertices):
        # The beginning and end of the interval give the distinguished side.
        if len(vertices) == 2:
            return ((),)
        i, j = vertices[0], vertices[-1]
        return tuple(left + right + ((i, k, j),)
                     for middle, k in enumerate(vertices[1:-1], start=1)
                     if separates(i, k, j)
                     for left in polygon(vertices[:middle + 1])
                     for right in polygon(vertices[middle:]))

    def cells(tetrahedra):
        return tuple(sorted(tuple(sorted(tet)) for tet in tetrahedra))

    for rim in rims(projected, incidence):
        disks = split_facets(facets, incidence, rim, a, b)
        if disks is None:
            continue
        from_a, from_b = disks
        exterior = [(*f, a) for f in from_a if a not in f]
        exterior.extend((*f, b) for f in from_b if b not in f)

        def lift(triangles):
            return [(*f, pole) for f in triangles for pole in (a, b)]

        # With no interior vertex, the whole rim bounds one Catalan interval.
        for triangles in polygon(rim):
            yield cells(exterior + lift(triangles))

        # The origin's neighbors delimit a fan and an independent pocket per arc.
        doubled = rim + rim
        for degree in range(3, len(rim) + 1):
            for indices in combinations(range(len(rim)), degree):
                intervals = tuple(zip(indices, indices[1:] + (indices[0] + len(rim),)))
                if not all(cross2(projected[doubled[i]], projected[doubled[j]]) > 0
                           for i, j in intervals):
                    continue
                bridge = [(a, b, doubled[i], doubled[j]) for i, j in intervals]
                pockets = [polygon(doubled[i:j + 1]) for i, j in intervals]
                for fillings in product(*pockets):
                    yield cells(exterior + bridge + lift(f for pocket in fillings for f in pocket))


def exhaustive_pair(points, a, b):
    tets, compatible, interior, incidence = complex_data(points)
    return {tuple(tets[i] for i in mesh)
            for mesh in triangulations(compatible, interior, incidence)
            if all(a in tets[i] or b in tets[i] for i in mesh)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", type=Path, help="JSON array of integer or rational triples")
    parser.add_argument("a", type=int)
    parser.add_argument("b", type=int)
    parser.add_argument("--cells", action="store_true", help="include all tetrahedralizations")
    parser.add_argument("--paths", action="store_true", help="test their face-adjacency duals")
    parser.add_argument("--compare", action="store_true", help="compare with the small exhaustive oracle")
    args = parser.parse_args()
    data = json.loads(args.points.read_text())
    if any(len(p) != 3 or any(type(x) not in (int, str) for x in p) for p in data):
        raise ValueError("coordinates must be integers or rational strings in triples")
    points = [tuple(map(Fraction, p)) for p in data]
    meshes = list(tetrahedralizations(points, args.a, args.b))
    if len(set(meshes)) != len(meshes):
        raise RuntimeError("enumerator emitted duplicate tetrahedralizations")
    summary = dict(Counter(len(mesh) for mesh in meshes))
    result = {"poles": [args.a, args.b], "total": len(meshes),
              "counts_by_tetrahedra": dict(sorted(summary.items()))}
    if args.compare:
        expected = exhaustive_pair(points, args.a, args.b)
        actual = set(meshes)
        if actual != expected:
            raise RuntimeError(f"comparison failed: {len(actual - expected)} extra and "
                               f"{len(expected - actual)} missing tetrahedralizations")
        result["matches_exhaustive"] = True
    if args.paths:
        paths = [path_in_dual(mesh) for mesh in meshes]
        result["hamiltonian_total"] = sum(path is not None for path in paths)
        result["hamiltonian_example"] = next((path for path in paths if path is not None), None)
    if args.cells:
        result["tetrahedralizations"] = meshes
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
