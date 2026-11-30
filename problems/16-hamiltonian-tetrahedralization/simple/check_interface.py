"""Verify the saved 84-vertex interface path and its sparse lifting obstruction."""

import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from runpy import run_path

from check import det

HERE = Path(__file__).resolve().parent


def require(test, message):
    if not test:
        raise ValueError(message)


def main():
    polytope = json.loads((HERE.parent / "hard-instance/polytope.json").read_text())
    witness = json.loads((HERE / "interface84.json").read_text())
    points, facets = polytope["vertices"], polytope["facets"]
    ordered = [tuple(sorted(cell)) for cell in witness["cells_in_path_order"]]
    check = run_path(str(HERE.parent / "hard-search/verify.py"))["check"]
    report = check(points, facets, ordered)
    cells = set(ordered)
    vertices = range(len(points))

    # Any strict lower facet must contain a nonzero-height vertex here.
    # A cell with four zero heights has a zero support function and another
    # zero-height vertex gives equality outside the cell.
    single_hits = sorted(set.intersection(*(set(cell) for cell in cells)))
    hits = [
        (x, y)
        for x, y in combinations(vertices, 2)
        if all(x in t or y in t for t in cells)
    ]
    require(
        not single_hits and hits == [tuple(witness["poles"])], "unexpected supports"
    )
    a, b = hits[0]

    boundary_owners = defaultdict(list)
    cones = set()
    upper = []
    lower = []
    negativity = {}
    for face_id, row in enumerate(facets):
        f = tuple(sorted(row))
        incident = set(f) & {a, b}
        require(len(incident) <= 1, "poles share a boundary facet")
        if incident:
            (owner,) = incident
        else:
            candidates = [p for p in (a, b) if tuple(sorted((*f, p))) in cells]
            require(len(candidates) == 1, "facet lacks a unique cone")
            (owner,) = candidates
            cones.add(tuple(sorted((*f, owner))))
            triangle = [points[v] for v in f]
            da, db = (det(*triangle, points[v]) for v in (a, b))
            require(da * db > 0, "poles must be strictly on the same side of the facet")

            # A support function over a zero-height facet f takes the value
            # h_owner * D_f(v)/D_f(owner) at vertex v. A second zero-height
            # comparison forces h_owner < 0 because the ratio is positive.
            zero = next(v for v in vertices if v not in (*f, a, b))
            dz = det(*triangle, points[zero])
            require(
                dz * da > 0, "zero-height comparison must be strictly off the facet"
            )
            negativity.setdefault(
                owner,
                {
                    "facet_index": face_id,
                    "facet": f,
                    "zero_vertex": zero,
                    "zero_det": dz,
                },
            )
            # With r = (-h_b)/(-h_a), comparing at the other pole gives
            # r < D_f(b)/D_f(a) for owner a, and r > that ratio for owner b.
            bound = (Fraction(db, da), face_id, f, owner, da, db)
            (upper if owner == a else lower).append(bound)
        for edge in combinations(f, 2):
            boundary_owners[edge].append(owner)

    require(
        all(len(owners) == 2 for owners in boundary_owners.values()),
        "boundary edge incidence mismatch",
    )
    central = {
        tuple(sorted((*edge, a, b)))
        for edge, (x, y) in boundary_owners.items()
        if x != y
    }
    require(cones | central == cells and not cones & central, "interface mismatch")
    require(set(negativity) == {a, b}, "each pole needs a cone to certify negativity")
    lo, hi = max(lower), min(upper)
    require(lo[0] >= hi[0], "ratio bounds admit a hypothetical sparse lifting")

    def describe(bound):
        ratio, face_id, face, owner, da, db = bound
        return {
            "ratio": str(ratio),
            "facet_index": face_id,
            "facet": face,
            "owner": owner,
            "pole_determinants": [da, db],
        }

    print(
        json.dumps(
            {
                **report,
                "central_tetrahedra": len(central),
                "unique_two_vertex_hitting_set": [a, b],
                "negative_height_comparisons": negativity,
                "strict_ratio_lower_bound": describe(lo),
                "strict_ratio_upper_bound": describe(hi),
            },
            indent=2,
        )
    )


if __name__ == "__main__":
    main()
