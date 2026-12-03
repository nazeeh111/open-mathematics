"""Validate exact rational fixtures and optionally read plantri ASCII rotation lists."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from runpy import run_path
import sys

from check import det, rotation_faces, validate
from cone import incidence
two_high = run_path(str(Path(__file__).with_name("two-high.py")))["two_high"]


def hull_facets(points):
    """Recover supports and boundary cycles by integer determinants."""
    patches = set()
    for i, j, k in combinations(range(len(points)), 3):
        signs = [det(points[i], points[j], points[k], p) for p in points]
        if any(signs) and (min(signs) == 0 or max(signs) == 0):
            patches.add(frozenset(v for v, s in enumerate(signs) if not s))
    facets = []
    for patch in sorted(patches, key=sorted):
        sides = {tuple(sorted(patch & other)) for other in patches if len(patch & other) == 2}
        cycle = [min(patch)]
        while len(cycle) < len(patch):
            options = [v for v in sorted(patch - set(cycle))
                       if tuple(sorted((cycle[-1], v))) in sides]
            assert options
            cycle.append(options[0])
        assert tuple(sorted((cycle[-1], cycle[0]))) in sides
        facets.append(cycle)
    return facets


def truncated_octahedron(keep):
    original = [tuple(sign * int(j == i) * 3 for j in range(3))
                for i, sign in product(range(3), (-1, 1))]
    result = []
    for i, a in enumerate(original):
        if i in keep:
            result.append(tuple(3 * x for x in a))
        else:
            for j, b in enumerate(original):
                if i // 2 != j // 2:
                    result.append(tuple(2 * x + y for x, y in zip(a, b)))
    return result


def check(points, name):
    facets = hull_facets(points)
    owners, incident = incidence(facets)
    high = [v for v, fs in incident.items() if len(fs) > 3]
    assert len(high) == 2
    dense = any(
        sum(tuple(sorted((x, v))) in owners for v in face) >= 2
        for x in high for face in facets if x not in face)
    result = two_high(facets)
    print(name, "dense" if dense else "sparse", len(points), "vertices,",
          validate(facets, result, points), "cells")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--plantri", action="store_true")
    if parser.parse_args().plantri:
        counts = Counter()
        for row in sys.stdin:
            size, rotations = row.split()
            graph = [[ord(x) - ord("a") + 1 for x in s] for s in rotations.split(",")]
            if sum(len(row) > 3 for row in graph) == 2:
                faces = rotation_faces(graph)
                validate(faces, two_high(faces))
                counts[int(size)] += 1
        assert counts
        print("checked", dict(sorted(counts.items())))
    else:
        points = [(0, 6, 0), (0, -6, 0), (2, 0, 8), (2, 0, -8),
                  (3, 3, 0), (3, -3, 0), (3, 0, 6), (3, 0, -6)]
        check(points, "Cut triangular bipyramid")
        check(truncated_octahedron({0, 1}), "Opposite octahedron corners")
        check(truncated_octahedron({0, 2}), "Adjacent octahedron corners")
