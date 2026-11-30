"""Verify a fixed rim whose full fan fails and whose other membrane works."""

from collections import defaultdict
import json

from membranes import cyclic_edges, edge, exhaustive_pair, hull_facets, tetrahedralizations


POINTS = (
    (4, -3, 2), (-2, 2, 2), (0, 5, 4), (-4, 3, 7),
    (-5, -7, -6), (2, 6, 7), (4, 6, 6), (7, 1, 5),
)
POLES = (0, 1)
RIM = (3, 4, 6, 5)
FULL_FAN = (
    (0, 1, 3, 4), (0, 1, 3, 5), (0, 1, 4, 6), (0, 1, 5, 6),
    (0, 3, 5, 7), (0, 4, 6, 7), (0, 5, 6, 7),
    (1, 2, 3, 5), (1, 2, 4, 6), (1, 2, 5, 6),
)
CUT = {(0, 1, 3, 5), (0, 1, 4, 6), (0, 5, 6, 7), (1, 2, 5, 6)}
PATH = (
    (0, 3, 4, 6), (0, 4, 6, 7), (0, 5, 6, 7), (0, 3, 5, 7),
    (0, 3, 5, 6), (1, 3, 5, 6), (1, 2, 3, 5), (1, 2, 5, 6),
    (1, 2, 4, 6), (1, 3, 4, 6),
)


def rim_edges(facets, mesh):
    """Recover the rim by comparing the pole labels of adjacent hull facets."""
    incidence = defaultdict(set)
    for facet in facets:
        vertices = set(facet)
        owner, = [set(tet) for tet in mesh if vertices <= set(tet)]
        poles = vertices.intersection(POLES) or owner.intersection(POLES)
        pole, = poles
        for i, j in cyclic_edges(facet):
            incidence[edge(i, j)].add(pole)
    return {e for e, owners in incidence.items() if len(owners) == 2}


def adjacent(x, y):
    return len(set(x) & set(y)) == 3


def main():
    facets = hull_facets(POINTS)
    expected = exhaustive_pair(POINTS, *POLES)
    actual = list(tetrahedralizations(POINTS, *POLES))
    assert len(actual) == len(set(actual)) and set(actual) == expected
    assert FULL_FAN in expected and tuple(sorted(PATH)) in expected

    rim = {edge(i, j) for i, j in cyclic_edges(RIM)}
    assert rim_edges(facets, FULL_FAN) == rim == rim_edges(facets, PATH)
    poles = set(POLES)
    def bridge_edges(mesh):
        return {tuple(sorted(set(tet) - poles)) for tet in mesh if poles <= set(tet)}

    assert {mesh for mesh in expected if bridge_edges(mesh) == rim
            and rim_edges(facets, mesh) == rim} == {FULL_FAN}
    assert all(not poles <= set(tet) for tet in PATH)

    remaining = set(FULL_FAN) - CUT
    assert CUT < set(FULL_FAN)
    assert len(remaining) > len(CUT) + 1
    assert all(not adjacent(x, y) for x in remaining for y in remaining)
    assert len(PATH) == len(set(PATH))
    assert all(adjacent(x, y) for x, y in zip(PATH, PATH[1:]))
    print(json.dumps({
        "poles": POLES, "rim": RIM, "all_fixed_pair_meshes": len(expected),
        "full_fan": FULL_FAN, "cut": sorted(CUT), "isolated_cells": sorted(remaining),
        "hamiltonian_path": PATH,
    }, indent=2))


if __name__ == "__main__":
    main()
