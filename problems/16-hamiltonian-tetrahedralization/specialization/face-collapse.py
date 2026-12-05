"""Exact obstructions to collapsing a missing triangular facet to one of its corners.

The first hull is an octahedron on 0,1,2,3,5,7 stacked at 035,157,237
with tips 4,6,8. In D-f, for f=357, every pair of its three neighboring
facets can be prescribed as the endpoints. But deleting the star of any
corner and then two more nodes disconnects the dual into four components.
A Hamilton path loses at most three components when two nodes are removed.

The second hull glues a capped 21-vertex polytope along 012. Its non-
Hamiltonian capped dual prevents a Hamiltonian boundary cycle. The same
three separators still obstruct the corner pulls. A Hamilton path through
the punctured attached patch may use one seam edge to reach the rest of the
boundary, and yields a spanning path of D-f. Each claim is checked below.
"""

import argparse
import json
import subprocess
import sys
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "degree4"))
from deletion84 import local_path
from generate import orient, supports

SMALL = [
    (0, 2, -1),
    (16, 1, 2),
    (0, 15, 0),
    (2, 7, -7),
    (3, 4, -5),
    (7, 2, -3),
    (9, 5, -3),
    (7, 8, -5),
    (2, 11, -6),
]
FACETS = [
    "012",
    "015",
    "023",
    "034",
    "045",
    "127",
    "156",
    "167",
    "238",
    "278",
    "345",
    "357",
    "378",
    "567",
]
f = frozenset((3, 5, 7))
seam = frozenset((0, 1, 2))


def named(s):
    return frozenset(map(int, s))


def links(fs):
    return tuple(tuple(j for j, g in enumerate(fs) if len(t & g) == 2) for t in fs)


def check_hull(points, fs):
    assert len(fs) == 2 * len(points) - 4 and set().union(*fs) == set(
        range(len(points))
    )
    assert supports(points, [sorted(t) for t in fs])
    assert all(
        orient(*(points[i] for i in t)) for t in combinations(range(len(points)), 4)
    )


def path(fs, start=None, end=None):
    nodes = sorted(fs, key=sorted)
    adj = links(nodes)
    choices = range(len(nodes)) if start is None else [nodes.index(start)]
    for k in choices:
        seq = local_path(adj, k, nodes.index(end) if end is not None else None)
        if seq:
            route = [nodes[i] for i in seq]
            assert len(route) == len(fs) and set(route) == set(fs)
            assert all(len(a & b) == 2 for a, b in pairwise(route))
            return route


def check_corner_cuts(fs):
    for apex, cut in [(3, ("015", "127")), (5, ("023", "127")), (7, ("015", "023"))]:
        remain = {t for t in fs if apex not in t} - set(map(named, cut))
        groups = []
        while remain:
            part = [remain.pop()]
            for t in part:
                other = {v for v in remain if len(t & v) == 2}
                remain -= other
                part.extend(other)
            groups.append(part)
        assert len(groups) == 4


def attached(fs):
    source = json.loads((ROOT / "hard-instance/polytope.json").read_text())["facets"]
    patch = [frozenset(t) for t in source[4:41]]
    cap = frozenset((0, 4, 5))
    names = dict(zip(sorted(cap), sorted(seam)))
    names.update(zip(sorted(set().union(*patch) - cap), range(9, 27)))
    patch = {frozenset(names[v] for v in t) for t in patch}
    capped = [seam, *sorted(patch, key=sorted)]
    rotation = [[j + 1 for j in row] for row in links(capped)]
    assert len(rotation) == 38 and all(len(row) == 3 for row in rotation)
    run_path(str(ROOT / "hard-instance/verify.py"))["verify_nonham"](rotation)
    big = (fs - {seam}) | patch
    outside = path(fs - {seam, f}, named("015"), named("567"))
    (owner,) = (t for t in patch if len(t & outside[0]) == 2)
    inside = path(patch, owner)
    assert outside and inside
    whole = inside[::-1] + outside
    assert len(whole) == len(big) - 1 and set(whole) == big - {f}
    assert all(len(a & b) == 2 for a, b in pairwise(whole))
    check_corner_cuts(big)
    return big, whole


def small_census(binary):
    counts = []
    for n in range(4, 10):
        rows = subprocess.run(
            [str(binary), "-a", str(n)], capture_output=True, check=True, text=True
        ).stdout.splitlines()
        exceptional = 0
        for line in rows:
            size, encoded = line.split()
            assert int(size) == n
            rotation = [
                [ord(letter) - ord("a") for letter in row] for row in encoded.split(",")
            ]
            faces = {
                frozenset((v, a, b))
                for v, row in enumerate(rotation)
                for a, b in zip(row, row[1:] + row[:1])
            }
            assert len(faces) == 2 * n - 4
            failed = {v for v in range(n) if not path({t for t in faces if v not in t})}
            exceptional += any(t <= failed and path(faces - {t}) for t in faces)
        counts.append((len(rows), exceptional))
    assert counts == [(1, 0), (1, 0), (2, 0), (5, 0), (14, 0), (50, 1)]
    print("Plantri types/failing types for n=4 through 9:", counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--plantri",
        type=Path,
        help="optional plantri 5.8 executable for small-type minimality",
    )
    args = parser.parse_args()
    if args.plantri:
        small_census(args.plantri.resolve())
    fs = set(map(named, FACETS))
    check_hull(SMALL, fs)
    contacts = [t for t in fs if len(t & f) == 2]
    assert len(contacts) == 3
    for s, t in combinations(contacts, 2):
        assert path(fs - {f}, s, t)
    check_corner_cuts(fs)
    assert {a for a in range(9) if path({t for t in fs if a not in t}) is None} == f
    big, route = attached(fs)
    assert len(big) == 50 and len(route) == 49
    points = json.loads(Path(__file__).with_name("face-collapse27.json").read_text())[
        "vertices"
    ]
    check_hull(points, big)
    positive = next(a for a in range(27) if path({t for t in big if a not in t}))
    print(
        "9 vertices: all three endpoint pairs on the missing facet are attainable; all three corner pulls fail."
    )
    print(
        f"27 vertices: boundary non-Hamiltonian, missing-facet path length 49; three corner pulls fail, apex {positive} succeeds."
    )


if __name__ == "__main__":
    main()
