"""Reconstruct the regular 84-point path from its two nonzero lifting heights."""

import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

from cycle_heights import verify_support
from weight_family import orient

ROOT = Path(__file__).resolve().parents[1]


def mesh_at(points, facets, a, b, ratio):
    if ratio <= 0 or a == b:
        raise ValueError("expected distinct vertices and a positive ratio")
    divisions = set()
    owners = defaultdict(list)
    cells = []
    for face in map(tuple, facets):
        triangle = [points[i] for i in face]
        da, db = (abs(orient(*triangle, points[i])) for i in (a, b))
        if da == db == 0:
            raise ValueError("this reconstruction expects noncofacial poles")
        if da and db:
            divisions.add(Fraction(db, da))
        if ratio * da == db:
            raise ValueError("ratio is on a chamber boundary")
        pole = a if ratio * da < db else b
        if pole not in face:
            cells.append(tuple(sorted((*face, pole))))
        for side in combinations(sorted(face), 2):
            owners[side].append(pole)
    for (x, y), pair in owners.items():
        assert len(pair) == 2
        if pair[0] != pair[1]:
            cells.append(tuple(sorted((a, b, x, y))))
    return cells, sorted(divisions)


def main():
    example = json.loads((ROOT / "hard-instance/polytope.json").read_text())
    path = json.loads((ROOT / "factors/apex10.json").read_text())["cells_in_path_order"]
    points, facets = example["vertices"], example["facets"]
    a, b = 10, 61
    ratio = Fraction(3, 10**9)
    cells, levels = mesh_at(points, facets, a, b, ratio)
    assert levels[0] < ratio < levels[1]
    assert len(set(cells)) == len(cells) == len(path) == 161
    assert set(cells) == set(map(tuple, map(sorted, path)))
    assert all(len(set(x) & set(y)) == 3 for x, y in pairwise(path))
    heights = [0] * len(points)
    heights[a], heights[b] = -ratio.denominator, -ratio.numerator
    verify_support(points, cells, heights)
    check = run_path(str(ROOT / "hard-search/verify.py"))["check"]
    report = check(points, facets, path)
    print(f"Open weight chamber: {levels[0]} < {ratio} < {levels[1]}")
    print(
        f"{len(cells)} strict lower cells; {len(cells) * (len(points) - 4)} off-cell inequalities; "
        f"{report['path_adjacencies']} path steps."
    )


if __name__ == "__main__":
    main()
