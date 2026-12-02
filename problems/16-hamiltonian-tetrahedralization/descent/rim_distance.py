"""Compare prescribed-facet minima with unrestricted exact mesh enumeration."""

import json
from itertools import combinations
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "simple"))
from fan_ports import spanning_paths
from membranes import complex_data, cross2, hull_facets, triangulations


# Cyclic integer approximations to regular rims. The hexagon has
# exact antipodal vertex pairs. All short angular arcs are tested below.
RIMS = [
    [(100, 0), (31, 95), (-81, 59), (-81, -59), (31, -95)],
    [(2, 0), (1, 2), (-1, 2), (-2, 0), (-1, -2), (1, -2)],
    [(100, 0), (62, 78), (-22, 97), (-90, 43), (-90, -43),
     (-22, -97), (62, -78)],
    [(10, 0), (7, 7), (0, 10), (-7, 7), (-10, 0), (-7, -7), (0, -10), (7, -7)],
]


def predicted_minimum(rim, i, j):
    m = len(rim)
    best = 2 * m - 4
    if i == j:
        return best
    for first, last in ((i, j), (j, i)):
        steps = (last - first) % m
        if steps + 1 == m:
            continue
        for split_offset in range(1, steps + 1):
            corner = rim[(first + split_offset) % m]
            finish = rim[(last + 1) % m]
            if cross2(rim[first], corner) > 0 and cross2(corner, finish) > 0:
                best = min(best, m + steps - 1)
    return best


def census(rim):
    m = len(rim)
    balanced = all(
        cross2(rim[i], rim[(i + step) % m]) > 0
        for i in range(m) for step in range(1, (m + 1) // 2)
    )
    points = [(0, 0, 1), (0, 0, -1)] + [(x, y, 0) for x, y in rim]
    facets = {(pole, i): frozenset((pole, 2 + i, 2 + (i + 1) % m))
              for pole in (0, 1) for i in range(m)}
    assert {frozenset(f) for f in hull_facets(points)} == set(facets.values())

    tets, compatible, interior, incidence = complex_data(points)
    minima = {}
    seen = set()
    for mesh in triangulations(compatible, interior, incidence):
        assert mesh not in seen
        seen.add(mesh)
        cells = [tets[i] for i in mesh]
        labels = [[key for key, facet in facets.items() if facet.issubset(cell)]
                  for cell in cells]
        for path in spanning_paths(cells):
            for first in labels[path[0]]:
                for last in labels[path[-1]]:
                    pair = tuple(sorted((first, last)))
                    minima[pair] = min(minima.get(pair, len(cells)), len(cells))

    pairs = set(combinations(sorted(facets), 2))
    assert set(minima) == pairs
    hist = Counter()
    exceptions = set()
    for pair, cell_count in minima.items():
        (_, i), (_, j) = pair
        difference = abs(i - j)
        distance = min(difference, m - difference)
        predicted = predicted_minimum(rim, i, j)
        assert cell_count == predicted, (m, pair, cell_count, predicted)
        distance_only = 2 * m - 4 if distance == 0 else m + distance - 1
        if cell_count != distance_only:
            exceptions.add(tuple(sorted((i, j))))
        hist[distance, cell_count] += 1
    if balanced:
        assert not exceptions
    return {"rim_vertices": m, "all_meshes": len(seen), "facet_pairs": len(pairs),
            "pairs_by_minimum": [
                {"distance": d, "minimum_cells": k, "pairs": n}
                for (d, k), n in sorted(hist.items())
            ], "exceptions_to_distance_only": sorted(exceptions)}


if __name__ == "__main__":
    angular = [census(rim) for rim in RIMS]
    skew_rim = [(50, 0), (-41, 29), (-43, -25), (47, -17), (49, -12), (50, -4)]
    irregular = census(skew_rim)
    assert irregular["exceptions_to_distance_only"] == [(0, 2)]
    # Move the pole line within the same base hexagon. Include two lines on a
    # rim diagonal and a line near a rim vertex as further degeneracy controls.
    translated = [census([(x - dx, y - dy) for x, y in RIMS[1]])
                  for dx, dy in ((1, 0), (0, 1), (-1, 0), (1, 1))]
    print(json.dumps({"angular": angular, "irregular": irregular,
                      "translated": translated}, indent=2))
