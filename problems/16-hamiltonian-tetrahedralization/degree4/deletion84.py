"""Single-vertex deletion and pulling-apex census on the exact 84-vertex hull.

Run with plain Python 3.10+ and assertions enabled. Use --table for every
successful apex. The default also verifies both stored 158-tetrahedron paths.
Each row in its JSON path is the base facet; adjoining the named apex gives
the tetrahedron. Boundary triangles missing the apex partition its cone, so
exact support, facet coverage and successive shared edges certify the mesh.

The original four tetrahedral sectors each have three interface edges in the
boundary dual. After deletion of
a degree-d vertex, exactly d-2 new faces fill its link. Full coverage and
strict supports certify this without choosing a combinatorial retriangulation.
For a prospective pulling apex, remove its incident triangles. Group surviving faces by their original
sectors; assign new faces explicitly. For each prospective apex, construct
every crossing edge between groups, including parallel edges. At least two disjoint 37-node copies
of the punctured cubic graph retain all their facets. Each intact copy needs
a distinct global endpoint by the three-edge-cut obstruction proved in
hard-instance/verify.py. If more than two survive the path is impossible.

A spanning path otherwise induces an edge-simple trail in the four-sector
graph from one forced endpoint sector to the other. All such trails are
tested. Each such trail prescribes the entry and exit of every visit. In each
sector, joining these segments by mandatory directed arcs used in the listed
order gives an equivalent single Hamilton path test. It covers singleton
segments and any number of visits. The final
assembled face order is checked independently for every positive case.
"""

import argparse
import json
import sys
from collections import Counter
from functools import cache
from itertools import combinations, pairwise
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "hard-instance"
sys.path.insert(0, str(SOURCE))
from generate import make_sphere, orient, supports


def hull_after(points, facets, vertex):
    """Certify every surviving or newly exposed triangle by an exact supporting plane."""
    removed = [f for f in facets if vertex in f]
    survivors = [f for f in facets if vertex not in f]
    ring = sorted(set().union(*map(set, removed)) - {vertex})
    assert len(ring) == len(removed)
    old_sets = set(map(frozenset, survivors))
    added = []
    for t in combinations(ring, 3):
        if frozenset(t) in old_sets:
            continue
        a, b, c = (points[j] for j in t)
        sides = [
            orient(a, b, c, p)
            for i, p in enumerate(points)
            if i != vertex and i not in t
        ]
        if min(sides) > 0 or max(sides) < 0:
            added.append(t)
    # The old strict supporting triangles persist. The output consists of
    # distinct strict triangles, every point occurs, and Euler bounds their
    # number by 2n-4. Thus these are exactly the facets of the new hull.
    hull = [*survivors, *added]
    assert (
        len(added) == len(ring) - 2
        and len(set(map(frozenset, hull))) == 2 * (len(points) - 1) - 4
    )
    assert set().union(*map(set, hull)) == set(range(len(points))) - {vertex}
    return hull, added


@cache
def local_path(adjacency, start, end, jumps=()):
    """Hamiltonian path in a patch, optionally with one free endpoint."""
    n = len(adjacency)
    masks = [sum(1 << j for j in row) for row in adjacency]
    for before, after in jumps:
        masks[before] |= 1 << after
        masks[after] |= 1 << before
    end_bit = 1 << end if end is not None else 0

    def search(v, unseen):
        if not unseen:
            return (v,) if end is None or v == end else None
        if v == end:
            return
        available = unseen | (1 << v)
        inspect = unseen
        leaves = 0
        while inspect:
            bit = inspect & -inspect
            inspect -= bit
            degree = (masks[bit.bit_length() - 1] & available).bit_count()
            if not degree:
                return
            if degree == 1 and bit != end_bit:
                if end is not None or leaves:
                    return
                leaves += 1
        options = masks[v] & unseen
        for index, (before, after) in enumerate(jumps):
            if v == before:
                if index and unseen & (1 << jumps[index - 1][1]):
                    return
                options &= 1 << after
            else:
                options &= ~(1 << after)
        while options:
            bit = options & -options
            options -= bit
            tail = search(bit.bit_length() - 1, unseen - bit)
            if tail:
                return (v, *tail)

    return search(start, ((1 << n) - 1) ^ (1 << start))


def sector_paths(rows, ports, visits):
    """List the local portions of one spanning trail of the four-sector graph."""
    reverse = visits[0][0] is None
    if reverse:
        visits = [(b, a) for a, b in reversed(visits)]
    pairs = [(ports[a][1], ports[b][1] if b is not None else None) for a, b in visits]
    terminals = set()
    for a, b in pairs:
        named = {a} if b is None else {a, b}
        if named & terminals:
            return
        terminals.update(named)
    jumps = tuple((x[1], y[0]) for x, y in pairwise(pairs))
    route = local_path(rows, pairs[0][0], pairs[-1][1], jumps)
    if not route:
        return
    cuts = [0, *(route.index(y) for _, y in jumps), len(route)]
    answer = [route[i:j] for i, j in pairwise(cuts)]
    assert all(
        r[0] == a and (b is None or r[-1] == b) for r, (a, b) in zip(answer, pairs)
    )
    return [r[::-1] for r in reversed(answer)] if reverse else answer


def find_path(sectors, original_patches, apex):
    boxes = [[f for f in box if apex not in f] for box in sectors]
    intact = [b for b in range(4) if original_patches[b] <= set(boxes[b])]
    # Each untouched 37-node patch H-s needs a distinct endpoint: a visit
    # without an endpoint could use only two of the three cut edges and
    # would close to a Hamilton cycle in the source's non-Hamiltonian H.
    assert len(intact) >= 2
    if len(intact) > 2:
        return
    adj = [[[] for f in box] for box in boxes]
    ports = [{} for box in boxes]
    sides = {}
    for b, box in enumerate(boxes):
        for i, f in enumerate(box):
            for edge in combinations(sorted(f), 2):
                if edge in sides:
                    c, j = sides.pop(edge)
                    if c == b:
                        adj[b][i].append(j)
                        adj[b][j].append(i)
                    else:
                        ports[b][edge] = (c, i)
                        ports[c][edge] = (b, j)
                else:
                    sides[edge] = (b, i)
    rows = [tuple(tuple(sorted(row)) for row in block) for block in adj]
    first, last = intact

    def traverse(trail, crossings):
        b = trail[-1]
        if b == last and len(set(trail)) == 4:
            visits = [[] for _ in boxes]
            for i, c in enumerate(trail):
                visits[c].append(
                    (
                        crossings[i - 1] if i else None,
                        crossings[i] if i < len(crossings) else None,
                    )
                )
            pieces = [sector_paths(rows[c], ports[c], visits[c]) for c in range(4)]
            if all(pieces):
                cursors = [iter(parts) for parts in pieces]
                return [boxes[c][k] for c in trail for k in next(cursors[c])]
        for edge, (c, _) in ports[b].items():
            if edge not in crossings and (
                answer := traverse(trail + [c], crossings + [edge])
            ):
                return answer

    return traverse([first], [])


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "--table",
        action="store_true",
        help="list the successful apices for each deletion",
    )
    args = parser.parse_args()
    data = json.loads((SOURCE / "polytope.json").read_text())
    points = data["vertices"]
    facets, blocks = make_sphere()
    assert facets == [tuple(t) for t in data["facets"]]
    patches = [set(map(frozenset, block)) for block in blocks]
    assert supports(points, facets)
    witnesses = [
        json.loads((HERE / name).read_text())
        for name in ("deletion84-witness.json", "deletion84-degree4-witness.json")
    ]
    census = {}
    degrees = {}
    found = set()
    # For a corner shared by three original sectors distribute the nine
    # new faces (in sorted triple order) so the number of crossing edges is
    # small. This is just a partition: geometry and completeness do not
    # require the groups to be convex or connected.
    colors = [
        (0, 3, 0, 0, 0, 0, 0, 0, 0),
        (0, 3, 0, 1, 1, 1, 3, 0, 0),
        (0, 2, 2, 0, 1, 2, 0, 1, 1),
        (2, 3, 1, 3, 3, 1, 1, 2, 2),
    ]
    for v in range(len(points)):
        degrees[v] = sum(v in f for f in facets)
        hull, added = hull_after(points, facets, v)
        sectors = []
        for j in range(4):
            old = facets[41 * j : 41 * (j + 1)]
            sectors.append([frozenset(f) for f in old if v not in f])
        if v < 4:
            assigned = colors[v]
        else:
            (owner,) = (j for j, sector in enumerate(sectors) if len(sector) < 41)
            assigned = (owner,) * len(added)
        assert len(assigned) == len(added)
        for f, j in zip(added, assigned):
            sectors[j].append(frozenset(f))
        assert sum(map(len, sectors)) == len(hull) and set().union(
            *map(set, sectors)
        ) == set(map(frozenset, hull))
        solved = []
        for apex in range(len(points)):
            if apex == v:
                continue
            if path := find_path(sectors, patches, apex):
                expected = {frozenset(f) for f in hull if apex not in f}
                assert len(path) == len(expected) and set(path) == expected
                assert all(len(a & b) == 2 for a, b in pairwise(path))
                solved.append(apex)
                for witness in witnesses:
                    if (v, apex) == (witness["deleted"], witness["apex"]):
                        stored = [frozenset(f) for f in witness["path"]]
                        assert (
                            set(stored) == expected
                            and len(stored) == len(expected) == 158
                        )
                        assert all(len(a & b) == 2 for a, b in pairwise(stored))
                        assert set(map(frozenset, added)) == set(
                            map(frozenset, witness["new_facets"])
                        )
                        found.add((v, apex))
        census[v] = solved
        if args.table:
            print(f"deleted {v}, degree {degrees[v]}: {len(solved)} apices {solved}")
    assert found == {(6, 30), (10, 30)}
    counts = {
        4: {12: 12, 10: 4},
        5: {12: 28, 10: 4, 0: 4},
        7: {12: 17, 10: 3},
        8: {12: 8},
        11: {12: 4},
    }
    for degree, histogram in counts.items():
        sizes = [len(census[v]) for v in census if degrees[v] == degree]
        assert Counter(sizes) == histogram
        print(
            f"Degree {degree}: {len(sizes)} deletions, {sum(sizes)} successful deletion/apex pairs."
        )
    assert {v for v, s in census.items() if not s} == {5, 25, 45, 65}
    assert set().union(*map(set, census.values())) == {
        v for v in census if degrees[v] == 4
    }
    assert (
        sum(map(len, census.values())) == 938
        and sum(bool(s) for s in census.values()) == 80
    )
    print(
        "80 of 84 deletions recover a pulling path; 938 of 6972 deletion/apex pairs succeed."
    )
    print(
        "Deleting either 6 or 10 recovers a certified 158-cell pulling path at apex 30."
    )


if __name__ == "__main__":
    main()
