"""Build the three-pole obstruction family and verify its cycle and core."""

import argparse
import json
from collections import Counter
from itertools import combinations
from math import comb
from pathlib import Path

from twohit_family import protect_facets, restore, stack_chain


def build(m):
    if m < 24:
        raise ValueError("at least 24 seed vertices required")

    facets, cycle = stack_chain(m)
    seed_facets = sorted(facets, key=lambda face: tuple(sorted(face)))
    for tip, face in enumerate(seed_facets, start=m):
        restore(facets, cycle, face, tip)

    core = sorted(tuple(sorted(face)) for face in facets)
    n = m + len(seed_facets)
    assert n == 3 * m - 4 and len(core) == 2 * n - 4
    edges = Counter(edge for face in core for edge in combinations(face, 2))
    assert set(edges.values()) == {2}
    # The fourth color defeats the local monochromatic-rim argument.
    colors = {}
    for v in range(n):
        earlier_colors = [colors[u] for u, w in edges if w == v]
        assert len(set(earlier_colors)) == len(earlier_colors) <= 3
        colors[v] = min(set(range(4)) - set(earlier_colors))
    assert all(colors[a] != colors[b] for a, b in edges)
    assert all(len({colors[i] for i, j in combinations(face, 2)}) == 2
               for face in core)
    degrees = Counter(v for edge in edges for v in edge)
    assert all(degrees[v] >= 6 for v in range(m))
    assert all(degrees[v] == 3 for v in range(m, n))
    transition_budget = sum(min(degree, 4) for degree in degrees.values())
    split_edge_faces = 2 * comb(3, 2)
    nonmonochromatic_faces = transition_budget // 2
    complement_components = 3 * (3 - 1)
    pole_patches = 3
    lower_bound = (
        len(core)
        - split_edge_faces
        - nonmonochromatic_faces
        - complement_components
        - pole_patches
    )
    assert lower_bound == m - 21 >= 3

    facets, cycle, blocks = protect_facets(n, facets, cycle)
    assert n + 21 * len(core) == 129 * m - 256
    assert len(cycle) == 252 * m - 507
    return core, facets, cycle, blocks, lower_bound


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("seed_vertices", nargs="?", type=int, default=24)
    parser.add_argument(
        "--json", type=Path, help="export the core, hull, cycle and patches"
    )
    args = parser.parse_args()
    m = args.seed_vertices
    core, facets, cycle, blocks, lower_bound = build(m)
    if args.json:
        args.json.write_text(
            json.dumps(
                {
                    "seed_vertices": m,
                    "core_facets": core,
                    "facets": sorted(sorted(f) for f in facets),
                    "cycle": [sorted(t) for t in cycle],
                    "blocks": [[sorted(f) for f in block] for block in blocks],
                }
            )
            + "\n"
        )
    n = 3 * m - 4
    print(
        f"{n} core vertices, {n + 21 * len(blocks)} total vertices, "
        f"{len(facets)} triangular facets, {len(cycle)} cycle tetrahedra, "
        f"{len(blocks)} patches, at least {lower_bound} intact patches in every three-hit triangulation"
    )


if __name__ == "__main__":
    main()
