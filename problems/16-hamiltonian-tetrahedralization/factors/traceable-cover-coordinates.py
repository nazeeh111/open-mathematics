"""Construct a general-position integer realization and verify retained mesh paths."""

import argparse
import hashlib
import json
import sys
from collections import defaultdict
from fractions import Fraction
from itertools import chain, combinations, pairwise
from math import isqrt
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "hard-instance"))
from generate import incidence, lift, orient

strictly_supports = run_path(str(HERE / "two-round-coordinates.py"))["strictly_supports"]


def harmonic_embedding(facets, edges):
    """Solve the unit-conductance Dirichlet problem by sparse star elimination."""
    fixed = facets[0]
    weights = defaultdict(dict)
    for u, v in edges:
        weights[u][v] = weights[v][u] = Fraction(1)
    interior = set(weights) - set(fixed)
    restore = []
    while interior:
        v = min(interior, key=lambda i: (len(weights[i]), i))
        local = weights.pop(v)
        total = sum(local.values())
        restore.append((v, [(i, w / total) for i, w in local.items()]))
        for i in local:
            del weights[i][v]
        for i, j in combinations(sorted(local), 2):
            w = weights[i].get(j, 0) + local[i] * local[j] / total
            weights[i][j] = weights[j][i] = w
        interior.remove(v)
    xy = dict(zip(fixed, [(0, 0), (1, 0), (0, 1)]))
    for v, row in reversed(restore):
        xy[v] = tuple(sum(w * xy[i][j] for i, w in row) for j in range(2))
    return xy


def coordinates(facets):
    edges = incidence(facets)
    rational = lift(facets, edges, harmonic_embedding(facets, edges))
    n = len(rational)
    prime = n + 1
    while any(prime % i == 0 for i in range(2, isqrt(prime) + 1)):
        prime += 1
    # Distinct labels modulo this prime give a nonzero Vandermonde affine
    # determinant for every quadruple. Increase scale until each supplied
    # triangular supporting plane remains strict after rounding and perturbation.
    digits = 8
    while True:
        points = [tuple(prime * round(x * 10**digits) + pow(i, j, prime)
                        for j, x in enumerate(p, 1)) for i, p in enumerate(rational)]
        if all(strictly_supports(points, f) for f in facets):
            return points, prime, digits
        digits += 4


def verify_mesh(points, facets, paths):
    cells = [tet for row in paths for tet in row]
    assert len(cells) == len(set(cells)) and all(len(t) == 4 for t in cells)
    assert all(len(t & u) == 3 for row in paths for t, u in pairwise(row))
    owners = defaultdict(list)
    volume = 0
    for t in cells:
        d = orient(*(points[v] for v in t))
        assert d
        volume += abs(d)
        for v in t:
            owners[t - {v}].append(v)
    assert {f for f, vs in owners.items() if len(vs) == 1} == facets
    for f, vs in owners.items():
        assert len(vs) <= 2
        if len(vs) == 2:
            s, t = [orient(*(points[j] for j in (*f, v))) for v in vs]
            assert s * t < 0
    assert volume == sum(abs(orient(*(points[v] for v in (*f, 0)))) for f in facets)
    return len(cells)


def replay(points, data, cycle_data):
    faces = list(map(frozenset, data["facets"]))
    boundary = set(faces)
    n = len(points)
    assert n == 283 and len(boundary) == len(faces) == 2 * n - 4
    assert set().union(*faces) == set(range(n))
    assert all(strictly_supports(points, f) for f in faces)
    ordered = [faces[i] for i in data["path"]]
    assert len(ordered) == len(boundary) and set(ordered) == boundary
    assert all(len(f & g) == 2 for f, g in pairwise(ordered))
    apex = data["cone_apex"]
    parts = [[faces[i] for i in section] for section in data["cone_paths"]]
    assert len(parts) == 2
    assert set(chain.from_iterable(parts)) == {f for f in faces if apex not in f}
    paths = [[f | {apex} for f in part] for part in parts]
    size = verify_mesh(points, boundary, paths)
    assert set(map(frozenset, cycle_data["facets"])) == boundary
    cycle = list(map(frozenset, cycle_data["cycle"]))
    assert len(cycle[0] & cycle[-1]) == 3
    size_cycle = verify_mesh(points, boundary, [cycle])
    return apex, size, [len(part) for part in parts], size_cycle


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="write the integer coordinate array in vertex-label order")
    parser.add_argument("--cycle", type=Path, default=HERE / "terminal-cycle.json")
    args = parser.parse_args()
    data = json.loads((HERE / "traceable-cover.json").read_text())
    points, prime, digits = coordinates(data["facets"])
    apex, size, lengths, size_cycle = replay(points, data, json.loads(args.cycle.read_text()))
    payload = (json.dumps(points, separators=(",", ":")) + "\n").encode("ascii")
    if args.json:
        args.json.write_bytes(payload)
    print(f"{len(points)} general-position integer vertices; {len(data['facets'])} strict supporting facets; "
          f"grid 10^{digits}, Vandermonde modulus {prime}.")
    print(f"Apex {apex}: {size} tetrahedra in paths of lengths {lengths}; "
          f"unrestricted cycle: {size_cycle} tetrahedra.")
    print("Coordinate JSON SHA-256:", hashlib.sha256(payload).hexdigest())


if __name__ == "__main__":
    main()
