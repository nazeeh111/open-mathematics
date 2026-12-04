"""Glue four punctured 21-vertex spheres directly to the faces of a tetrahedron.

The boundary is a simplicial sphere: each gluing replaces one triangular
disk by another with the same boundary and 18 fresh interior vertices. Its
maximal planar graph is 3-connected, so Steinitz gives a convex realization.
In every convex realization each seam is precisely the plane section bounded
by its three exposed edges. The four caps can therefore be cut off, including
when seams meet on core edges. Each halfspace contains the three other patch
interiors on the same side as the opposite core corner (the same side of the
separating boundary cycle). The remaining central piece is the tetrahedron.
Each reverse assembly step flips the two cells facing the seam. Their tips
cross the triangular section in its relative interior: intersection on an
exposed hull edge would put both tips on that edge. Thus all replacements
checked combinatorially here are nondegenerate and preserve their support.
"""

import argparse
import json
import sys
from collections import Counter
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from assemble import pulling_orders, read_pieces, splice
from family import cells_form_cycle, stack

sys.path.insert(0, str(HERE.parent / "degree4"))
from deletion84 import local_path


def cap_pair(loop, seam):
    (i,) = (i for i, t in enumerate(loop) if seam <= t)
    return frozenset((seam & loop[i - 1], seam & loop[(i + 1) % len(loop)]))


def exposed_faces(cells):
    count = Counter(frozenset(f) for c in cells for f in combinations(sorted(c), 3))
    assert set(count.values()) <= {1, 2}
    return {f for f, n in count.items() if n == 1}


def build():
    data = json.loads((HERE.parent / "hard-instance/polytope.json").read_text())
    _, pieces = read_pieces([frozenset(f) for f in data["facets"]])
    template, cap = pieces[0]
    faces = [cap, *(f for f in template if f != cap)]
    cubic = [[j + 1 for j, g in enumerate(faces) if len(f & g) == 2] for f in faces]
    assert len(cubic) == 38 and all(len(row) == 3 for row in cubic)
    # This is the actual capped template dual. The exhaustive original DFS
    # excludes a cycle visiting all 38 nodes independently of their labeling.
    run_path(str(HERE.parent / "hard-instance" / "verify.py"))["verify_nonham"](cubic)
    # One all-realizations cone cycle for each available cap contact pair.
    alternatives = {}
    for loop in pulling_orders(template, True):
        alternatives.setdefault(cap_pair(loop, cap), loop)
    assert len(alternatives) >= 2
    private = sorted(set().union(*template) - cap)
    core = frozenset(range(4))
    facets = {core - {i} for i in core}
    patches = []
    for j in range(4):
        seam = core - {j}
        labels = dict(zip(sorted(cap), sorted(seam)))
        labels.update(zip(private, range(4 + 18 * j, 4 + 18 * (j + 1))))

        def mapped(s, mapping=labels):
            return frozenset(mapping[v] for v in s)

        patch = {mapped(f) for f in template if f != cap}
        patches.append(patch)
        loops = [[mapped(t) for t in loop] for loop in alternatives.values()]
        if j == 0:
            cycle = loops[0]
            assert exposed_faces(cycle) == patch | {seam}
            stack(cycle, seam, j)
        else:
            host_contacts = cap_pair(cycle, seam)
            other = next(
                loop for loop in loops if cap_pair(loop, seam) != host_contacts
            )
            cycle = splice(cycle, other, seam, True)
            assert cycle
        facets.remove(seam)
        facets.update(patch)
        assert cells_form_cycle(cycle)
        assert exposed_faces(cycle) == facets
    assert len(facets) == 148 and set().union(*facets) == set(range(76))
    return facets, patches, cycle


def check_apices(facets, patches):
    # In a private-apex pull each untouched H-s patch needs an endpoint: with
    # zero endpoints its <=3 cut edges allow only one two-port spanning
    # segment, closing to a forbidden cycle in H. At a core apex each of its
    # three incident patches has just one surviving interface.
    histogram = Counter()
    for v in range(76):
        all_faces = {f for f in facets if v not in f}
        counts = []
        for patch in patches:
            part = patch & all_faces
            assert part
            ports = sum(len(f & g) == 2 for f in part for g in all_faces - part)
            assert ports <= 3
            counts.append((len(part) == 37, ports))
        intact = sum(ok for ok, cut in counts)
        leaves = sum(cut == 1 for ok, cut in counts)
        assert sum(ok or cut <= 1 for ok, cut in counts) >= 3
        if v < 4:
            assert intact == 1 and leaves == 3
        else:
            assert intact == 3
        histogram[intact, leaves] += 1
    assert histogram == {(1, 3): 4, (3, 0): 72}
    print(
        "Apex counts by (intact patches, one-interface patches):",
        dict(sorted(histogram.items())),
    )


def two_paths(facets, patches):
    for apex in range(4, 76):
        boxes = [
            sorted((f for f in patch if apex not in f), key=sorted) for patch in patches
        ]
        links = [
            tuple(tuple(j for j, g in enumerate(box) if len(f & g) == 2) for f in box)
            for box in boxes
        ]
        for match in [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]:
            paths = []
            for a, b in match:
                interface = [
                    (i, j)
                    for i, f in enumerate(boxes[a])
                    for j, g in enumerate(boxes[b])
                    if len(f & g) == 2
                ]
                if not interface:
                    break
                ((i, j),) = interface
                left = local_path(links[a], i, None)
                right = local_path(links[b], j, None)
                if not left or not right:
                    break
                route = [boxes[a][k] for k in reversed(left)] + [
                    boxes[b][k] for k in right
                ]
                paths.append([f | {apex} for f in route])
            if len(paths) == 2:
                flat = paths[0] + paths[1]
                assert len(flat) == len(set(flat))
                assert set(flat) == {f | {apex} for f in facets if apex not in f}
                assert all(len(x & y) == 3 for path in paths for x, y in pairwise(path))
                return apex, paths
    raise AssertionError("No matching cover found")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--json", type=Path, help="write facets and a tetrahedron cycle"
    )
    args = parser.parse_args()
    facets, patches, cycle = build()
    check_apices(facets, patches)
    apex, paths = two_paths(facets, patches)
    print(
        f"Pulling at {apex} gives two disjoint paths with {len(paths[0])} and {len(paths[1])} cells."
    )
    if args.json:
        args.json.write_text(
            json.dumps(
                {
                    "facets": sorted(sorted(f) for f in facets),
                    "cycle": [sorted(t) for t in cycle],
                    "pulling_apex": apex,
                    "pulling_paths": [[sorted(t) for t in path] for path in paths],
                }
            )
            + "\n"
        )
    print(
        f"76 vertices, {len(facets)} facets, {len(cycle)} cyclically ordered tetrahedra."
    )
