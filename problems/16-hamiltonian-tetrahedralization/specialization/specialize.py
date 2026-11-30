"""Enumerate small rational convex 3-polytope triangulations by uniform specialization."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import json
from math import lcm, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "obstruction"))
from enumerate import complex_data, orient, path_in_dual, triangulations


def read_points(filename):
    if filename is None:
        data = list(product((0, 1), repeat=3))
    elif filename == "-":
        data = json.load(sys.stdin)
    else:
        with Path(filename).open() as source:
            data = json.load(source)
    if not isinstance(data, list) or any(not isinstance(p, (list, tuple)) or len(p) != 3 or
                                         any(type(c) not in (int, str) for c in p) for p in data):
        raise ValueError("expected an array of coordinate triples of integers or quoted rational numbers")
    return [tuple(map(Fraction, p)) for p in data]


def integer_coordinates(points):
    # A common positive scaling leaves all determinant signs and incidences unchanged.
    scale = lcm(*(v.denominator for p in points for v in p))
    return [tuple(int(v*scale) for v in p) for p in points]


def old_facets(points):
    vertices = set(range(len(points)))
    if len(vertices) < 4 or len(set(points)) != len(points):
        raise ValueError("expected at least four distinct vertices")
    faces = set()
    for a,b,c in combinations(points,3):
        heights = [orient(a,b,c,p) for p in points]
        low, high = min(heights), max(heights)
        if low == high == 0:
            continue
        if low >= 0 or high <= 0:
            faces.add(frozenset(i for i,h in enumerate(heights) if h == 0))
    if not faces:
        raise ValueError("expected full affine dimension three")
    for v in vertices:
        active = [f for f in faces if v in f]
        if not active or frozenset.intersection(*active) != {v}:
            raise ValueError(f"point {v} is not an extreme vertex of the hull")
    return faces


def displacement(points):
    # The cubic coefficient for indices i<j<k<l is their positive Vandermonde.
    dirs = [(i, i*i, i**3) for i in range(len(points))]
    def moved(t):
        return [tuple(x + t*d for x,d in zip(p,v)) for p,v in zip(points,dirs)]
    plus, minus = moved(1), moved(-1)
    epsilon = Fraction(1)
    flats = set()
    for indices in combinations(range(len(points)),4):
        a, up, down = [orient(*(array[i] for i in indices)) for array in (points,plus,minus)]
        cubic = prod(j-i for i,j in combinations(indices,2))
        quadratic = (up+down)/2 - a
        linear = (up-down)/2 - cubic
        coeff = (a, linear, quadratic, cubic)
        first = next(i for i,c in enumerate(coeff) if c)
        if first:
            flats.add(indices)
        tail = sum(map(abs, coeff[first+1:]))
        if tail:
            epsilon = min(epsilon, abs(coeff[first])/(2*tail))
    return epsilon, moved(epsilon), flats


def families(points):
    tets, compatible, interior, incidence = complex_data(integer_coordinates(points))
    for ids in triangulations(compatible, interior, incidence):
        yield tuple(tets[i] for i in ids)


def solve(points, check_direct=False, emit_cells=False):
    points = [tuple(map(Fraction,p)) for p in points]
    faces = old_facets(integer_coordinates(points))
    step, perturbed, flats = displacement(points)
    supporting = {q for f in faces for q in combinations(sorted(f),4)}
    interior_flat = flats-supporting
    multiplicities = Counter()
    generic_count = rejected = 0
    for t in families(perturbed):
        generic_count += 1
        if any(cell in interior_flat for cell in t):
            rejected += 1
            continue
        multiplicities[tuple(cell for cell in t if cell not in flats)] += 1
    if check_direct and set(families(points)) != set(multiplicities):
        raise RuntimeError("recovered families differ from direct target enumeration")
    histogram = Counter(multiplicities.values())
    report = dict(vertices=len(points), step=str(step), flat_quadruples=len(flats),
                  nonsupporting_flat_quadruples=len(interior_flat), uniform=generic_count,
                  rejected=rejected, eligible=generic_count-rejected, recovered=len(multiplicities),
                  lifts_per_filling=dict(sorted(histogram.items())))
    hamiltonian = 0
    first_witness = None
    if emit_cells:
        report["fillings"] = []
    for cells in sorted(multiplicities):
        path = path_in_dual(cells)
        if path is not None:
            hamiltonian += 1
            if first_witness is None:
                first_witness = path
        if emit_cells:
            report["fillings"].append(dict(cells=cells, lifts=multiplicities[cells], path=path))
    report.update(hamiltonian=hamiltonian, nonhamiltonian=len(multiplicities)-hamiltonian,
                  first_hamiltonian_path=first_witness)
    if check_direct:
        report["direct_cell_sets_match"] = True
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("coordinates", nargs="?", help="JSON file, '-' for stdin, or omit for the unit cube")
    parser.add_argument("--check-direct", action="store_true", help="compare the exact set of recovered fillings to direct enumeration")
    parser.add_argument("--list", action="store_true", help="include every target filling, fiber size, and a path if one exists")
    args = parser.parse_args()
    try:
        result = solve(read_points(args.coordinates), args.check_direct, args.list)
    except (OSError, ValueError, ZeroDivisionError) as err:
        parser.exit(2, f"{parser.prog}: {err}\n")
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
