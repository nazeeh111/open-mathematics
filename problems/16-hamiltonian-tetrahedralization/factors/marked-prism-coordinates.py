"""Integer odd-parity and nonagon fixtures for the two marked-prism constructions."""

import json
import sys
from collections import defaultdict
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from two_facets import facets

construct = run_path(str(HERE / "marked-prism-lift.py"))["construct"]
expanded = run_path(str(HERE / "expanded-prism.py"))
solver = run_path(str(HERE / "marked-prism.py"))
orient = run_path(str(HERE.parent / "obstruction" / "enumerate.py"))["orient"]


def check_row(points, boundary, row):
    """Check the path, boundary, oriented face incidences and exact volume."""
    assert len(row) == len(set(row))
    assert all(len(a & b) == 3 for a, b in pairwise(row))
    owners = defaultdict(list)
    volume = 0
    for cell in row:
        signed = orient(*(points[v] for v in sorted(cell)))
        assert signed
        volume += abs(signed)
        for v in cell:
            owners[cell - {v}].append(v)
    assert {face for face, tips in owners.items() if len(tips) == 1} == boundary
    for face, tips in owners.items():
        assert len(tips) <= 2
        if len(tips) == 2:
            values = [orient(*(points[v] for v in (*face, t))) for t in tips]
            assert values[0] * values[1] < 0
    assert volume == sum(abs(orient(*(points[v] for v in (*face, 0)))) for face in boundary)


def realize(m, marks):
    # Project the two poles to the mean of the convex parabolic rim.
    scale = 100000 * m
    points = [(scale * i, scale * i * i, 0) for i in range(m)]
    center = tuple(sum(p[k] for p in points) // m for k in range(3))
    points.extend([(*center[:2], scale), (*center[:2], -scale)])
    ports = [frozenset((i, (i + 1) % m, m + layer)) for layer in (0, 1) for i in range(m)]
    base = set(ports)
    boundary = base.copy()
    fixed = set()
    assert set(facets(points)) == boundary
    for a, b in marks:
        # Stack just beyond the two matched facets near their shared edge.
        seam = ports[a] & ports[b]
        s, t = seam
        midpoint = [(points[s][k] + points[t][k]) // 2 for k in range(3)]
        tip = tuple(x + (x - center[k]) // 1000 for k, x in enumerate(midpoint))
        label = len(points)
        points.append(tip)
        for face in (ports[a], ports[b]):
            boundary.remove(face)
            boundary.update((face - {v}) | {label} for v in seam)
            fixed.add(face | {label})
        assert set(facets(points)) == boundary
    return points, base, boundary, fixed


def check(m, marks, saved_order=None):
    points, base, boundary, fixed = realize(m, marks)
    retained = construct(m, marks)
    check_row(points, boundary, retained)
    assert fixed <= set(retained)
    case, cycle = expanded["cycle"](m, marks)
    assert len(cycle) == len(set(cycle)) and set(cycle) == boundary
    assert all(len(a & b) == 2 for a, b in pairwise(cycle + cycle[:1]))
    apex, pull = expanded["pulling_path"](cycle)
    assert set(pull) == {face | {apex} for face in boundary if apex not in face}
    check_row(points, boundary, pull)
    if saved_order is not None:
        # An independently stored retaining path may use a different order.
        check_row(points, boundary, saved_order)
        assert fixed <= set(saved_order)
        for q in range(m + 2):
            cells = list(fixed | {face | {q} for face in base if q not in face})
            adj = [sum(1 << j for j, t in enumerate(cells) if len(t & c) == 3) for c in cells]
            assert solver["hp"](adj) is None
        assert not fixed <= set(pull)
        print(f"All {m + 2} central apices fail with {len(fixed)} exterior cells frozen.")
    print(f"Rim {m}, {case} case: retaining path {len(retained)}, "
          f"boundary cycle {len(cycle)}, full-hull pull {len(pull)} at apex {apex}.")
    return case


if __name__ == "__main__":
    assert check(5, [(0, 1)]) == "odd"
    data = json.loads((HERE / "marked-prism-nine.json").read_text())
    check(data["rim_size"], data["matching"], list(map(frozenset, data["traversal"])))
