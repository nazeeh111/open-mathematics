"""Extend a rational convex hull to one with an explicit Hamiltonian cone cycle.

Input JSON has vertices as rational triples and facets as cyclic lists of
zero-based labels. The step bound is the fraction of the centroid-to-face
vector traveled beyond the chosen center or midpoint.
"""
import argparse
from collections import Counter, defaultdict, deque
from fractions import Fraction
from itertools import combinations, pairwise
import json
from math import gcd, lcm
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "simple"))
from cone import incidence, perimeter, require


def mean(points):
    return tuple(sum(c) / len(points) for c in zip(*points))


def integers(row):
    denominator = lcm(*(v.denominator for v in row))
    values = [int(v * denominator) for v in row]
    divisor = gcd(*values)
    return tuple(x // divisor for x in values) if divisor else tuple(values)


def homogeneous(point):
    return integers((*point, 1))


def plane(points, face, inside):
    a, b, c = (points[t] for t in face[:3])
    u = tuple(y-x for x, y in zip(a, b))
    v = tuple(y-x for x, y in zip(a, c))
    n = tuple(u[(i+1)%3]*v[(i+2)%3] - u[(i+2)%3]*v[(i+1)%3] for i in range(3))
    row = integers((*n, -sum(x*y for x, y in zip(n, a))))
    sign = evaluate(row, inside)
    require(sign != 0, "degenerate facet or non-interior reference")
    return row if sign < 0 else tuple(-x for x in row)


def evaluate(plane_row, point_row):
    a, b, c, d = plane_row
    x, y, z, w = point_row
    return a*x + b*y + c*z + d*w


def validate_facets(points, facets, planes):
    incident, vertices = incidence(facets)
    require(set(vertices) == set(range(len(points))), "unused input or extension vertex")
    hpoints = list(map(homogeneous, points))
    for f in facets:
        row = planes[tuple(sorted(f))]
        for i, point in enumerate(hpoints):
            height = evaluate(row, point)
            require(height == 0 if i in f else height < 0, "incorrect facet support")
        # The given cycle must traverse the boundary of its convex polygon.
        if len(f) > 3:
            axis = max(range(3), key=lambda k: abs(row[k]))
            a, b = (axis+1)%3, (axis+2)%3
            for u, v in zip(f, f[1:] + f[:1]):
                x, y = points[u][a], points[u][b]
                dx, dy = points[v][a]-x, points[v][b]-y
                areas = [dx*(points[k][b]-y) - dy*(points[k][a]-x)
                         for k in f if k != u and k != v]
                require(min(areas) > 0 or max(areas) < 0, "incorrect facet cycle")
    return incident


class Extension:
    def __init__(self, points, facets, max_step):
        self.points = list(points)
        self.center = mean(points)
        self.inside = homogeneous(self.center)
        self.max_step = max_step
        self.facets = {tuple(sorted(f)): f for f in facets}
        require(len(self.facets) == len(facets), "duplicate facet")
        self.planes = {key: plane(points, f, self.inside) for key, f in self.facets.items()}
        self.owners = validate_facets(self.points, facets, self.planes)
        self.exponents = []

    def insert(self, target, visible):
        """Take the first allowed dyadic step, then cone the visible boundary."""
        visible = {tuple(sorted(f)) for f in visible}
        horizon = Counter(e for f in visible for e in perimeter(self.facets[f]))
        direction = tuple(x-c for x, c in zip(target, self.center))
        exponent = 0
        while True:
            step = Fraction(1, 2**exponent)
            if step <= self.max_step:
                point = tuple(x + step*v for x, v in zip(target, direction))
                hpoint = homogeneous(point)
                if all(evaluate(row, hpoint) > 0 if f in visible
                       else evaluate(row, hpoint) < 0 for f, row in self.planes.items()):
                    break
            exponent += 1
        self.exponents.append(exponent)
        label = len(self.points)
        self.points.append(point)
        for f in visible:
            del self.facets[f]
            del self.planes[f]
        for side, count in horizon.items():
            if count == 1:
                f = (*side, label)
                self.facets[f] = f
                self.planes[f] = plane(self.points, f, self.inside)
        return label


def disk_tree(owners, disk):
    graph = defaultdict(list)
    for side, (i, j) in owners.items():
        if i in disk and j in disk:
            graph[i].append((j, side))
            graph[j].append((i, side))
    root = min(disk)
    seen = {root}
    queue = deque([root])
    tree = []
    while queue:
        i = queue.popleft()
        for j, side in sorted(graph[i]):
            if j not in seen:
                queue.append(j)
                seen.add(j)
                tree.append((i, j, side))
    require(seen == disk, "disconnected disk of facets avoiding the apex")
    return tree


def triangle(a, b, c):
    return tuple(sorted((a, b, c)))


def open_fan(row, u, v, tip):
    """Fan the boundary arc of a polygon from u to v with side uv omitted."""
    i = row.index(u)
    direction = -1 if row[(i+1) % len(row)] == v else 1
    require(row[(i-direction) % len(row)] == v, "docking side missing")
    chain = [row[(i+direction*k) % len(row)] for k in range(len(row))]
    return [triangle(tip, x, y) for x, y in pairwise(chain)]


def extend_disk(state, points, facets, disk, tree):
    if not tree:
        i, = disk
        f = facets[i]
        tip = state.insert(mean([points[t] for t in f]), [f])
        return [triangle(tip, u, v) for u, v in perimeter(f)]

    i, j, (u, v) = tree[0]
    tip = state.insert(mean([points[u], points[v]]), [facets[i], facets[j]])
    centers = {i: tip, j: tip}
    cycle = open_fan(facets[i], u, v, tip) + open_fan(facets[j], v, u, tip)
    for parent, child, (u, v) in tree[1:]:
        old_tip = centers[parent]
        old_triangle = triangle(u, v, old_tip)
        k = cycle.index(old_triangle)
        if u not in cycle[k-1]:
            u, v = v, u
        require({u, old_tip} <= set(cycle[k-1]) and
                {v, old_tip} <= set(cycle[(k+1) % len(cycle)]),
                "the current cycle does not enter and leave on the two fan edges")
        tip = state.insert(mean([points[u], points[v]]), [old_triangle, facets[child]])
        centers[child] = tip
        cycle[k:k+1] = [triangle(tip, u, old_tip), *open_fan(facets[child], u, v, tip),
                        triangle(tip, v, old_tip)]
    return cycle


def extend(vertices, facets, apex=0, max_step=Fraction(1)):
    require(0 <= apex < len(vertices) and max_step > 0, "invalid apex or step bound")
    require(all(len(p) == 3 and all(type(x) in (int, str, Fraction) for x in p)
                for p in vertices), "expected integer or exact rational triples")
    points = [tuple(map(Fraction, p)) for p in vertices]
    facets = [tuple(f) for f in facets]
    state = Extension(points, facets, max_step)
    disk = {i for i, f in enumerate(facets) if apex not in f}
    tree = disk_tree(state.owners, disk)
    triangles = extend_disk(state, points, facets, disk, tree)
    boundary = list(state.facets.values())
    validate_facets(state.points, boundary, state.planes)
    require(len(set(triangles)) == len(triangles), "repeated triangle in cycle")
    require(set(triangles) == {f for f in state.facets if apex not in f},
            "cycle does not cover the full disk")
    require(set(f for f in state.facets if apex in f) ==
            {tuple(sorted(f)) for f in facets if apex in f}, "apex star changed")
    cells = [(apex, *triangle) for triangle in triangles]
    require(all(len(set(t) & set(u)) == 3 for t, u in pairwise(cells + cells[:1])),
            "successive cells do not share a triangle")
    return {"vertices": [[str(x) for x in p] for p in state.points], "facets": boundary,
            "apex": apex, "cycle": cells, "original_vertices": len(points),
            "disk_facets": len(disk), "dyadic_exponents": state.exponents}


def examples():
    """Check every apex of three small hulls at exact rational coordinates."""
    tetrahedron = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)]
    inputs = [("tetrahedron", tetrahedron, list(combinations(range(4), 3)))]
    for name, rim in (("triangular prism", [(0, 0), (1, 0), (0, 1)]),
                      ("cube", [(0, 0), (1, 0), (1, 1), (0, 1)])):
        m = len(rim)
        points = [(x, y, z) for z in (0, 1) for x, y in rim]
        facets = [tuple(range(m)), tuple(range(m, 2*m))]
        facets.extend((i, (i+1)%m, m+(i+1)%m, m+i) for i in range(m))
        inputs.append((name, points, facets))
    for name, points, facets in inputs:
        counts = set()
        for apex in range(len(points)):
            result = extend(points, facets, apex)
            f = result["disk_facets"]
            require(len(result["vertices"]) == len(points) + max(1, f-1),
                    "incorrect extension size")
            counts.add((len(result["vertices"]), len(result["cycle"])))
        print(json.dumps({"example": name, "apices_checked": len(points),
                          "vertex_cell_counts": sorted(counts)}))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path, help="omit to check the built-in examples")
    parser.add_argument("--apex", type=int, default=0)
    parser.add_argument("--max-step", type=Fraction, default=Fraction(1))
    parser.add_argument("--output", type=Path, help="write full coordinates, hull and cycle")
    args = parser.parse_args()
    if args.input is None:
        examples()
        return
    data = json.loads(args.input.read_text())
    result = extend(data["vertices"], data["facets"], args.apex, args.max_step)
    if args.output:
        args.output.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print(json.dumps({"original_vertices": result["original_vertices"],
                      "extended_vertices": len(result["vertices"]),
                      "disk_facets": result["disk_facets"], "cycle_cells": len(result["cycle"]),
                      "largest_dyadic_exponent": max(result["dyadic_exponents"])}))


if __name__ == "__main__":
    main()
