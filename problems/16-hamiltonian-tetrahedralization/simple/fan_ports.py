"""Exhaust all meshes and all Hamiltonian end contacts of the eight-point hull."""

from collections import Counter
from itertools import combinations
import json

from fan_gap import POINTS
from membranes import complex_data, hull_facets, triangulations


def simplex_faces(cells, size):
    return {face for cell in cells for face in combinations(cell, size)}


def spanning_paths(cells):
    neighbors = [[] for _ in cells]
    for i, j in combinations(range(len(cells)), 2):
        if len(set(cells[i]) & set(cells[j])) == 3:
            neighbors[i].append(j)
            neighbors[j].append(i)

    def extend(path, used):
        if len(path) == len(cells):
            if path[0] < path[-1]:
                yield tuple(path)
            return
        for j in neighbors[path[-1]]:
            if j not in used:
                yield from extend(path + [j], used | {j})

    for i in range(len(cells)):
        yield from extend([i], {i})


def main():
    facets = sorted(tuple(sorted(f)) for f in hull_facets(POINTS))
    hull_edges = simplex_faces(facets, 2)
    seams = set()
    for tip in (0, 1):
        neighbors = {v for f in facets if tip in f for v in f if v != tip}
        assert len(neighbors) == 3
        seams.add(tuple(sorted(neighbors)))
    assert seams == {(3, 4, 7), (2, 3, 4)}

    core = POINTS[2:]
    core_facets = [tuple(v + 2 for v in f) for f in hull_facets(core)]
    assert set(map(frozenset, core_facets)) == (
        {frozenset(f) for f in facets if min(f) >= 2} | set(map(frozenset, seams))
    )
    assert all(sum(v in f for f in core_facets) == 4 for v in range(2, 8))

    candidates, compatible, interior, incidence = complex_data(POINTS)
    minima = {}
    frequencies = Counter()
    sizes = Counter()
    by_omissions = Counter()
    smallest_paths = []
    seen = set()
    for ids in triangulations(compatible, interior, incidence):
        assert ids not in seen
        seen.add(ids)
        cells = [candidates[i] for i in ids]
        count = len(cells)
        interior_edges = simplex_faces(cells, 2) - hull_edges
        omitted = len(seams - simplex_faces(cells, 3))
        assert len(interior_edges) >= omitted + 1
        assert count == len(POINTS) - 3 + len(interior_edges)
        by_omissions[omitted, len(interior_edges)] += 1
        contacts = {
            i: [f for f in facets if set(f) <= set(cell)]
            for i, cell in enumerate(cells)
        }
        available = set()
        traceable = False
        for path in spanning_paths(cells):
            traceable = True
            if count == 6:
                smallest_paths.append([cells[i] for i in path])
            for f in contacts[path[0]]:
                for g in contacts[path[-1]]:
                    available.add(tuple(sorted((f, g))))
        for pair in available:
            minima[pair] = min(minima.get(pair, count), count)
        frequencies.update(available)
        sizes[count, traceable] += 1

    assert set(minima) == set(combinations(facets, 2))
    assert len(seen) == 132 and sum(n for (_, ok), n in sizes.items() if ok) == 128
    assert min(minima.values()) == 6 and smallest_paths
    print(json.dumps({
        "total_meshes": len(seen),
        "mesh_counts": [
            {"tetrahedra": n, "traceable": ok, "count": total}
            for (n, ok), total in sorted(sizes.items())
        ],
        "section_counts": [
            {"omitted": s, "interior_edges": i, "count": total}
            for (s, i), total in sorted(by_omissions.items())
        ],
        "unrestricted_minimum_paths_up_to_reversal": smallest_paths,
        "facet_pairs": [
            {"facets": pair, "minimum_tetrahedra": minima[pair],
             "supporting_meshes": frequencies[pair]}
            for pair in sorted(minima)
        ],
    }, indent=2))


if __name__ == "__main__":
    main()
