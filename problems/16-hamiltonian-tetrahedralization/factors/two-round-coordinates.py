"""Generate and check general-position integer coordinates for the 351-vertex example.

Run with ordinary Python 3.10+ and assertions enabled. Coordinates are in
the certificate's 0-based vertex order. --json FILE writes the integer array;
the default regenerates it in memory and prints its compact JSON hash.
"""

import argparse
import hashlib
import json
import sys
from itertools import pairwise
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "hard-instance"))
from generate import barycentric_embedding, incidence, lift, orient


def strictly_supports(points, triangle):
    a, b, c = (points[i] for i in triangle)
    u = [x - y for x, y in zip(b, a)]
    v = [x - y for x, y in zip(c, a)]
    nx, ny, nz = (
        u[(j + 1) % 3] * v[(j + 2) % 3] - u[(j + 2) % 3] * v[(j + 1) % 3]
        for j in range(3)
    )
    level = nx * a[0] + ny * a[1] + nz * a[2]
    sign = None
    for i, (x, y, z) in enumerate(points):
        if i in triangle:
            continue
        value = nx * x + ny * y + nz * z - level
        if value == 0 or (sign is not None and (value > 0) != sign):
            return False
        sign = value > 0
    return sign is not None


def general_position(points):
    # Modulo this prime every four-row affine determinant is Vandermonde.
    # The labels are distinct residues, so no quadruple is coplanar.
    prime = 353
    assert len(points) < prime and all(prime % d for d in range(2, 19))
    return [
        tuple(prime * x + pow(i, j, prime) for j, x in enumerate(pt, 1))
        for i, pt in enumerate(points)
    ]


def coordinates(facets):
    edges = incidence(facets)
    drawing = barycentric_embedding(facets, edges)
    rational = lift(facets, edges, drawing)
    # The 10^11 grid is directly tested; no support tolerance is used.
    rounded = [tuple(round(x * 10**11) for x in p) for p in rational]
    assert all(strictly_supports(rounded, t) for t in facets)
    return general_position(rounded)


def crossing(points, before, after):
    shared = before[0] & before[1]
    tips = sorted(before[0] ^ before[1])
    assert len(shared) == 3 and len(tips) == 2
    labels = tips + sorted(shared)
    coefficients = [
        (-1) ** j * orient(*(points[v] for v in labels[:j] + labels[j + 1 :]))
        for j in range(5)
    ]
    if coefficients[0] < 0:
        coefficients = [-c for c in coefficients]
    # After division by the sum of the first two coefficients, these are
    # positive segment and triangle barycentric weights at the same point.
    assert min(coefficients[:2]) > 0 > max(coefficients[2:])
    assert sum(coefficients) == 0
    for axis in range(3):
        assert sum(c * points[v][axis] for c, v in zip(coefficients, labels)) == 0
    five = frozenset(labels)
    assert set(before) == {five - {v} for v in tips}
    assert set(after) == {five - {v} for v in shared}


def replay(points, data):
    facets = list(map(frozenset, data["facets"]))
    n = len(points)
    assert n == 351 and len(set(facets)) == len(facets) == 2 * n - 4
    assert set().union(*facets) == set(range(n))
    assert all(strictly_supports(points, t) for t in facets)
    apex = data["apex"]
    mesh = {t | {apex} for t in facets if apex not in t}
    assert len(mesh) == 686
    rounds = data["rounds"]
    assert list(map(len, rounds)) == [4, 4]
    for schedule in rounds:
        inputs = set()
        outputs = set()
        for move in schedule:
            before = list(map(frozenset, move["old"]))
            after = list(map(frozenset, move["new"]))
            assert len(before) == 2 and len(after) == 3
            crossing(points, before, after)
            assert set(before) <= mesh and not inputs.intersection(before)
            assert not mesh.intersection(after) and not outputs.intersection(after)
            inputs.update(before)
            outputs.update(after)
        mesh = (mesh - inputs) | outputs
    path = list(map(frozenset, data["path"]))
    assert set(path) == mesh and len(path) == len(mesh) == 694
    assert all(len(x & y) == 3 for x, y in pairwise(path))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--json",
        type=Path,
        help="write compact coordinate array in certificate label order",
    )
    args = parser.parse_args()
    data = json.loads((HERE / "two-parallel-rounds.json").read_text())
    points = coordinates(data["facets"])
    replay(points, data)
    payload = (json.dumps(points, separators=(",", ":")) + "\n").encode("ascii")
    print(
        f"351 integer points, maximum coordinate magnitude {max(abs(x) for p in points for x in p).bit_length()} bits."
    )
    print(
        "698 strict supporting facets, 8 strict segment/triangle crossings, and the 694-cell path verified."
    )
    print("Coordinate JSON SHA-256:", hashlib.sha256(payload).hexdigest())
    if args.json:
        args.json.write_bytes(payload)
