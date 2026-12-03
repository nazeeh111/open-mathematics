"""Verify three nested triangular annuli on an integer-coordinate convex polytope."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

SIMPLE = Path(__file__).resolve().parents[1] / "simple"
sys.path.insert(0, str(SIMPLE))
check = run_path(str(SIMPLE / "check.py"))


def build():
    directions = [(1, 0), (0, 1), (-1, -1)]
    points = [(r*x, r*y, r*r) for r in range(1, 5) for x, y in directions]
    apex = len(points)
    points.append((0, 0, 40))
    facets = [(0, 1, 2)]
    path = [(0, 1, 2)]
    entrance = {0, 1}
    for band in range(3):
        inner = [3*band + k for k in range(3)]
        outer = [v + 3 for v in inner]
        # Order the band by its radial-edge adjacencies.
        cycle = []
        for i in range(3):
            j = (i + 1) % 3
            facets.append((inner[i], inner[j], outer[j], outer[i]))
            cycle.extend([(inner[i], outer[i], outer[j]),
                          (inner[i], inner[j], outer[j])])
        assert all(len(set(cycle[i]) & set(cycle[(i+1) % 6])) == 2 for i in range(6))
        start, = [i for i, t in enumerate(cycle) if entrance <= set(t)]
        order = cycle[start:] + cycle[:start]
        path.extend(order)
        entrance = set(order[-1]) & set(outer)
        assert len(entrance) == 2
    facets.extend((apex, 9+i, 9+(i+1) % 3) for i in range(3))
    return points, facets, apex, path


if __name__ == "__main__":
    points, facets, apex, base_path = build()
    # Recover every true facet independently from its supporting plane.
    hull = set()
    for a, b, c in combinations(points, 3):
        signs = [check["det"](a, b, c, p) for p in points]
        if min(signs) == 0 < max(signs) or min(signs) < 0 == max(signs):
            hull.add(frozenset(i for i, d in enumerate(signs) if not d))
    assert hull == set(map(frozenset, facets))
    certificate = {"apex": apex, "tetrahedra": [(*t, apex) for t in base_path]}
    total = check["validate"](facets, certificate, points)
    print(f"{len(points)} extreme vertices, {len(hull)} facets, three annuli, {total} path cells")
