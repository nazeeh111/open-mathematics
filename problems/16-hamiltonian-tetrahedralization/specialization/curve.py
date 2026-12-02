"""Test every real parameter on a closed rational interval for a polynomial family.

Coordinates are rational scalars or lists of coefficients in increasing degree.
Optional ports are two labeled triangular hull facets. Tested with SymPy 1.13.1.

Every affine orientation minor is a rational polynomial in t. Isolate the
union of their real zeros in the input interval, including the interval
endpoints as separate strata. No nonzero minor changes sign between events.
At an irrational event the simultaneous root table specifies exactly which
minors vanish. All remaining signs agree with their values at a rational
point in the isolator. Thus the signed circuits, valid cell sets and possible
face-adjacency orders are constant on each open stratum, and the point
strata include tangencies, shared roots and geometry lost at a single t.
"""

import argparse
from itertools import combinations
import json
from pathlib import Path
import sys

import sympy as sp

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE / "irrational"))
from decision import complex_from_signs, solve_signs

sys.path.insert(0, str(HERE.parent / "obstruction"))
from enumerate import orient, triangulations

T = sp.Symbol("t")


def rational(value):
    if type(value) not in (int, str):
        raise ValueError("coordinates and bounds require integers or rational strings")
    return sp.Rational(value)


def coordinate(value):
    coeffs = value if isinstance(value, list) else [value]
    if not coeffs:
        raise ValueError("empty coefficient list")
    return sum(rational(v) * T**i for i, v in enumerate(coeffs))


def strata(curve, lo, hi):
    """Partition the interval; identifiers refer to the returned event order."""
    minors = {q: sp.Poly(orient(*(curve[i] for i in q)), T)
              for q in combinations(range(len(curve)), 4)}
    # Multiple determinants can vanish at exactly the same algebraic number.
    # Simultaneous isolation marks every polynomial having that root.
    polys = [sp.Poly(T - lo, T), sp.Poly(T - hi, T)]
    indices = {}
    for q, poly in minors.items():
        if poly.degree() > 0:
            indices[q] = len(polys)
            polys.append(poly)
    events = sp.intervals(polys, inf=lo, sup=hi, strict=True)
    if not events or events[0][0] != (lo, lo) or events[-1][0] != (hi, hi):
        raise ArithmeticError("failed to isolate the requested closed interval")

    def signs_at(sample, zeros):
        return {q: 0 if indices.get(q) in zeros else int(sp.sign(poly.eval(sample)))
                for q, poly in minors.items()}

    for j, ((a, b), zeros) in enumerate(events):
        if j:
            left = events[j-1][0][1]
            if left >= a:
                raise ArithmeticError("root intervals must be strictly separated")
            sample = (left + a) / 2
            yield {"open_between_events": [j-1, j], "sample": str(sample)}, signs_at(sample, {})
        if a == b:
            record = {"event": j, "rational": str(a)}
        else:
            poly = polys[min(zeros)]
            record = {"event": j, "isolating_interval": [str(a), str(b)],
                      "polynomial": [str(c) for c in reversed(poly.all_coeffs())]}
        yield record, signs_at((a+b)/2, zeros)


def port_path(cells, first, last):
    sets = list(map(frozenset, cells))
    neighbors = [[j for j, d in enumerate(sets) if len(c & d) == 3] for c in sets]
    starts = [i for i, c in enumerate(sets) if first <= c]
    finishes = {i for i, c in enumerate(sets) if last <= c}

    def visit(i, remaining, path):
        if not remaining:
            return [cells[j] for j in path] if i in finishes else None
        if i in finishes:
            return None
        for j in neighbors[i]:
            if j in remaining:
                result = visit(j, remaining - {j}, path + [j])
                if result is not None:
                    return result
        return None

    for i in starts:
        result = visit(i, set(range(len(cells))) - {i}, [i])
        if result is not None:
            return result
    return None


def check_ports(n, signs, ports):
    data = complex_from_signs(n, signs)
    tets, compatible, interior, incidence = data
    # In full-dimensional convex position no three distinct vertices are
    # collinear. A triangle is a true facet iff all other signs agree strictly.
    for face in ports:
        sides = set()
        for v in set(range(n)) - face:
            ordered = (*sorted(face), v)
            inversions = sum(a > b for a, b in combinations(ordered, 2))
            sides.add((-1)**inversions * signs[tuple(sorted(ordered))])
        if sides not in ({1}, {-1}):
            return {"both_facets_present": False}
    witness = None
    total = valid = 0
    for mesh in triangulations(compatible, interior, incidence):
        total += 1
        path = port_path([tets[i] for i in mesh], *ports)
        if path is not None:
            valid += 1
            if witness is None:
                witness = path
    return {"both_facets_present": True, "total_meshes": total,
            "admitting_ports": valid, "path": witness}


def decide(data):
    lo, hi = map(rational, data["interval"])
    if lo >= hi:
        raise ValueError("expected two increasing rational bounds")
    points = [tuple(map(coordinate, p)) for p in data["vertices"]]
    n = len(points)
    if n < 4 or any(len(p) != 3 for p in points):
        raise ValueError("expected at least four triples")
    ports = data.get("ports")
    if ports is not None:
        if (len(ports) != 2 or any(len(f) != 3 or len(set(f)) != 3 or
                any(type(i) is not int or not 0 <= i < n for i in f) for f in ports)
                or set(ports[0]) == set(ports[1])):
            raise ValueError("expected two distinct labeled triangular ports")
        ports = list(map(frozenset, ports))
    records = []
    for record, signs in strata(points, lo, hi):
        try:
            ordinary = solve_signs(n, signs, first=True)
        except ValueError as exc:
            record["invalid_vertex_configuration"] = str(exc)
        else:
            record["hamiltonian"] = ordinary["hamiltonian"]
            record["path"] = ordinary["path"]
            if ports is not None:
                record["prescribed"] = check_ports(n, signs, ports)
        records.append(record)
    return records


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("family", nargs="?", type=Path, default=HERE / "curve-octahedron.json")
    args = parser.parse_args()
    print(json.dumps(decide(json.loads(args.family.read_text())), indent=2))
