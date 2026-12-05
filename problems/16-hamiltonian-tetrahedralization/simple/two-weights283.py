"""Certify a strict two-height regular Hamiltonian mesh on the 283 integer vertices."""

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

from two_weights import mesh_at, orient, verify_support

HERE = Path(__file__).resolve().parent
FACTORS = HERE.parent / "factors"
transit = run_path(str(FACTORS / "traceable-one-flip.py"))["transit"]
verify_mesh = run_path(str(FACTORS / "traceable-cover-coordinates.py"))["verify_mesh"]


def thresholds(points, facets, z, k):
    events = defaultdict(list)
    for f in facets:
        corner = [points[i] for i in sorted(f)]
        a, b = [abs(orient(*corner, points[i])) for i in (z, k)]
        assert a or b
        if a and b:
            events[Fraction(b, a)].append(f)
    return events


def port_order(mesh, apex, site, source, groups):
    bases = list(map(frozenset, source["facets"]))
    order = source["path"]
    other = {
        j: {f | {apex} for f in group if apex not in f}
        for j, group in enumerate(groups) if j != site
    }
    remaining = set(mesh) - set().union(*other.values())
    row = []
    for h, j in enumerate(order):
        part = remaining if j == site else other[j]
        assert part <= mesh
        if len(part) == 1:
            row.extend(part)
            continue
        assert 0 < h < len(order) - 1
        enter = (bases[j] & bases[order[h - 1]]) | {apex}
        leave = (bases[j] & bases[order[h + 1]]) | {apex}
        row.extend(transit(part, enter, leave))
    assert set(row) == mesh and len(row) == len(mesh)
    assert all(len(t & s) == 3 for t, s in pairwise(row))
    return row


def tie_routes():
    # Test both owners at the ac and bc ports even if two or three faces
    # switch at once. The failures concern this particular local transit.
    generic = run_path(str(FACTORS / "octahedral-port-flip.py"))
    mesh = {f | {"z"} for f in generic["boundary"]() if "z" not in f and f != frozenset("abc")}
    options = [("a", "BCz"), ("b", "ACz"), ("c", "ABz")]
    valid = []
    for n in range(1, 4):
        for chosen in combinations(options, n):
            post = mesh.copy()
            for x, seam in chosen:
                shared = frozenset(seam)
                post -= {shared | {x}, shared | {"k"}}
                post.update((shared - {v}) | {x, "k"} for v in shared)
            # Enumerate all paths instead of assuming a particular traversal.
            start, = (t for t in post if frozenset("acz") <= t)
            end, = (t for t in post if frozenset("bcz") <= t)

            def visit(t, left):
                if t == end:
                    return not left
                return any(visit(s, left - {s}) for s in left if len(t & s) == 3)

            if visit(start, post - {start}):
                valid.append("".join(x for x, seam in chosen))
    assert valid == ["a", "b", "c", "ab"]
    return valid


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--thresholds", action="store_true", help="print every exact positive facet threshold")
    parser.add_argument("--all-sites", action="store_true", help="replay the 31 eligible choices on these coordinates")
    args = parser.parse_args()
    source = json.loads((FACTORS / "traceable-boundary-example.json").read_text())
    data = json.loads((FACTORS / "traceable-cover.json").read_text())
    points = json.loads((FACTORS / "traceable-cover-coordinates.json").read_text())
    facets = list(map(frozenset, data["facets"]))
    groups = [set() for _ in source["facets"]]
    for f, j in zip(facets, data["groups"]):
        groups[j].add(f)
    z, k = 148, 149
    events = thresholds(points, facets, z, k)
    levels = sorted(events)
    assert len(levels) == 556 and all(len(fs) == 1 for fs in events.values())
    assert events[levels[0]] == [frozenset((27, 143, 144))]
    assert events[levels[1]] == [frozenset((24, 144, 145))]
    ratio = Fraction(1, 8)
    assert levels[0] < ratio < levels[1]
    cells, checked = mesh_at(points, facets, z, k, ratio)
    assert checked == levels
    mesh = set(map(frozenset, cells))
    cone = {f | {z} for f in facets if z not in f}
    shared = frozenset((143, 144, z))
    axis = {27, k}
    assert cone - mesh == {shared | {v} for v in axis}
    assert mesh - cone == {(shared - {v}) | axis for v in shared}
    row = port_order(mesh, z, 42, source, groups)
    verify_mesh(points, set(facets), [row])
    heights = [0] * len(points)
    heights[z], heights[k] = -8, -1
    verify_support(points, row, heights)
    print(f"{len(levels)} distinct positive thresholds. First chamber after the first switch: "
          f"{levels[0]} < 1/8 < {levels[1]}.")
    print(f"Axis 27--149: {len(mesh)} lower tetrahedra, {len(row)-1} path contacts, "
          f"{len(mesh)*(len(points)-4)} strict off-cell lifting inequalities.")
    print("Successful prescribed local transits by first-switch labels:", ", ".join(tie_routes()))
    if args.all_sites:
        seed_order = source["path"]
        bases = list(map(frozenset, source["facets"]))
        for site in source["cover"]:
            j = seed_order.index(site)
            c, = bases[site] & bases[seed_order[j-1]] & bases[seed_order[j+1]]
            private = sorted(set().union(*groups[site]) - bases[site])
            tip = private[3 + sorted(bases[site]).index(c)]
            other = private[6]
            switches = thresholds(points, facets, tip, other)
            low, high = sorted(switches)[:2]
            assert len(switches[low]) == 1
            middle = Fraction(low.numerator + high.numerator, low.denominator + high.denominator)
            raw, _ = mesh_at(points, facets, tip, other, middle)
            path = port_order(set(map(frozenset, raw)), tip, site, source, groups)
            assert len(path) == 560
            weights = [0] * len(points)
            weights[tip], weights[other] = -middle.denominator, -middle.numerator
            verify_support(points, path, weights)
        print("31 distinct pole pairs each certify a 560-cell strict regular Hamiltonian mesh.")
    if args.thresholds:
        for level in levels:
            print(level, [sorted(f) for f in events[level]])


if __name__ == "__main__":
    main()
