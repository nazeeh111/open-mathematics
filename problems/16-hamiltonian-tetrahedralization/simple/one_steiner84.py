"""Verify one edge midpoint, or one nearby exterior point, for an 84-vertex hull.

The small face-walk certificate is sufficient to reconstruct the ordered mesh
in both geometries. Only Python's standard library is required.
"""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import pairwise
import json
from math import lcm
from pathlib import Path
from runpy import run_path

from check import det
from cone import require

HERE = Path(__file__).resolve().parent
EXT = run_path(str(HERE.parent / "specialization" / "extension_hull.py"))
VERIFY = run_path(str(HERE.parent / "hard-search" / "verify.py"))["check"]


def refine(facets, apex, walk, midpoint):
    bases = list(map(frozenset, facets))
    disk = {i for i, f in enumerate(bases) if apex not in f}
    require(set(walk) == disk, "walk does not span the apex disk")
    require(all(len(bases[i] & bases[j]) == 2 for i, j in pairwise(walk)),
            "walk jumps between facets")
    repeats = [f for f, count in Counter(walk).items() if count > 1]
    require(len(repeats) == 1 and len(walk) == len(disk) + 1, "unexpected multiplicities")
    host, = repeats
    k = walk.index(host)
    require(0 < k and k+3 < len(walk) and walk[k+2] == host,
            "expected one out-and-back detour at an internal path vertex")
    leaf = walk[k+1]
    edge = bases[host] & bases[leaf]
    incoming = bases[walk[k-1]] & bases[host] & edge
    outgoing = bases[walk[k+3]] & bases[host] & edge
    require(len(incoming) == len(outgoing) == 1 and incoming != outgoing,
            "expected opposite sides of the split host triangle")
    start, = incoming
    end, = outgoing
    z, = bases[host] - edge
    w, = bases[leaf] - edge
    replacement = [(start, midpoint, z), (start, midpoint, w),
                   (midpoint, end, w), (midpoint, end, z)]
    tris = [bases[f] for f in walk[:k]] + list(map(frozenset, replacement))
    tris.extend(bases[f] for f in walk[k+3:])
    cells = [tuple(sorted((*tri, apex))) for tri in tris]
    require(len(cells) == len(set(cells)) == len(disk)+2, "cell count mismatch")
    require(all(len(set(t) & set(u)) == 3 for t, u in pairwise(cells)),
            "path adjacency failure")
    return tuple(sorted(edge)), (host, leaf), cells


def midpoint_geometry(vertices, facets, apex, edge, split, cells):
    # Work on the integer coordinates of twice the original hull.
    points = [tuple(2*x for x in p) for p in vertices]
    u, v = edge
    points.append(tuple(x+y for x, y in zip(vertices[u], vertices[v])))
    m = len(points)-1
    bases = {frozenset(set(t) - {apex}) for t in cells}
    original_volume = 0
    expected = set()
    for i, face in enumerate(facets):
        f = set(face)
        a, b, c = (points[j] for j in face)
        off = [det(a, b, c, p) for j, p in enumerate(points[:-1]) if j not in f]
        require(min(off) > 0 or max(off) < 0, "invalid original support")
        if apex in f:
            continue
        original_volume += abs(det(a, b, c, points[apex]))
        if i in split:
            z, = f - set(edge)
            expected.update((frozenset((u, m, z)), frozenset((v, m, z))))
        else:
            expected.add(frozenset(f))
    # The original hull facets meet properly. Splitting exactly the two
    # triangles at their shared edge midpoint subdivides both sides alike.
    require(len(facets) == 2*len(vertices)-4 and expected == bases,
            "boundary subdivisions mismatch")
    volumes = [abs(det(*(points[j] for j in t))) for t in cells]
    require(min(volumes) > 0 and sum(volumes) == original_volume, "volume mismatch")
    return tuple(Fraction(x, 2) for x in points[m])


def outer_geometry(vertices, facets, apex, edge, split, cells, max_step):
    points = [tuple(map(Fraction, p)) for p in vertices]
    state = EXT["Extension"](points, list(map(tuple, facets)), max_step)
    target = EXT["mean"]([points[i] for i in edge])
    state.insert(target, [facets[i] for i in split])
    boundary = list(state.facets.values())
    EXT["validate_facets"](state.points, boundary, state.planes)
    require({tuple(sorted(set(t)-{apex})) for t in cells} ==
            {tuple(sorted(f)) for f in boundary if apex not in f}, "incorrect extended disk")
    scale = lcm(*(q.denominator for p in state.points for q in p))
    integer_points = [tuple(int(scale*q) for q in p) for p in state.points]
    report = VERIFY(integer_points, boundary, cells)
    return state.points[-1], state.exponents[0], report


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--max-step", type=Fraction, default=Fraction(1, 1024))
    cli.add_argument("--output", type=Path, help="export the complete ordered mesh and both sites")
    args = cli.parse_args()
    require(args.max_step > 0, "step bound must be positive")
    data = json.loads((HERE.parent / "hard-instance" / "polytope.json").read_text())
    certificate = json.loads((HERE / "one_steiner84.json").read_text())
    vertices, facets = data["vertices"], data["facets"]
    apex = certificate["apex"]
    edge, split, cells = refine(facets, apex, certificate["face_walk"], len(vertices))
    site = midpoint_geometry(vertices, facets, apex, edge, split, cells)
    exterior, exponent, report = outer_geometry(vertices, facets, apex, edge, split,
                                                cells, args.max_step)
    result = {"apex": apex, "edge": edge, "split_facets": split, "tetrahedra": len(cells),
              "midpoint": list(map(str, site)), "exterior_point": list(map(str, exterior)),
              "dyadic_exponent": exponent, "exterior_pairwise_tests": report["pairwise_intersections"]}
    if args.output:
        args.output.write_text(json.dumps({**result, "cells_in_path_order": cells}) + "\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
