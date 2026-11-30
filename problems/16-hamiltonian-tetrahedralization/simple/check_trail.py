"""Compare the trail test to actual polygon triangulations and face-adjacent orders."""

import json
from functools import lru_cache
from itertools import pairwise, product
from pathlib import Path

from check import rotation_faces, validate
from cone import incidence
from trail_cone import solve
from trail_reduce import solve as reduced_solve


@lru_cache(None)
def triangulations(polygon):
    if len(polygon) == 2:
        return [()]
    return [
        left + right + (tuple(sorted((polygon[0], polygon[k], polygon[-1]))),)
        for k in range(1, len(polygon) - 1)
        for left in triangulations(polygon[: k + 1])
        for right in triangulations(polygon[k:])
    ]


def has_path(triangles):
    sets = list(map(set, triangles))
    adj = [sum(1 << j for j, b in enumerate(sets) if len(a & b) == 2) for a in sets]
    full = (1 << len(sets)) - 1

    @lru_cache(None)
    def visit(i, rest):
        if not rest:
            return True
        choices = adj[i] & rest
        while choices:
            bit = choices & -choices
            if visit(bit.bit_length() - 1, rest ^ bit):
                return True
            choices ^= bit
        return False

    return any(visit(i, full ^ (1 << i)) for i in range(len(sets)))


def check(points, facets):
    _, incident = incidence(facets)
    found = 0
    for apex in sorted(incident):
        disk = [tuple(f) for f in facets if apex not in f]
        expected = any(
            has_path([t for group in blocks for t in group])
            for blocks in product(*(triangulations(f) for f in disk))
        )
        result = solve(facets, apex)
        assert result["status"] == ("sat" if expected else "unsat")
        reduced = reduced_solve(facets, apex)
        assert reduced["spanning_trail"] == expected
        if expected:
            validate(facets, result, points)
            trail = result["trail"]
            edges = [tuple(sorted((a, b))) for a, b in pairwise(trail)]
            assert len(set(edges)) == len(edges)
            assert set(trail) == {i for i, f in enumerate(facets) if apex not in f}
            found += 1
    return found, len(incident)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    example = json.loads((root / "obstruction/small/example.json").read_text())
    rotation = [[ord(c) - ord("a") + 1 for c in row] for row in example["rotations"]]
    facets = [[v - 1 for v in row] for row in rotation_faces(rotation)]
    points = [example["vertices"][c] for c in sorted(example["vertices"])]
    print("Cuboctahedron, successful/total apices:", check(points, facets))
    example = json.loads((root / "hard-search/chronology14.json").read_text())
    print(
        "Capped octahedron, successful/total apices:",
        check(example["vertices"], example["facets"]),
    )
