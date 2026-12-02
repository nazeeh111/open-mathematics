"""Remove a singleton facet excursion by a strict vertex-only flip.

Saved walks certify all sixteen apices of boundary Steiner cost one on the
84-point realization. --output writes all reconstructed walks and mesh orders.
"""
import argparse
from collections import Counter
from itertools import combinations, pairwise
import json
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
PROBLEM = HERE.parent
check = run_path(str(PROBLEM / "hard-search/verify.py"))["check"]
orient = run_path(str(PROBLEM / "obstruction/enumerate.py"))["orient"]

# Delete facets 45..81, and use temporary node -1 adjacent to the two outside
# neighbors of ports 45 and 46. Each digit indexes the sorted neighbors of
# the current node. The resulting exterior path works for every omitted leaf.
EXTERIOR = {
    10: (106, "221220012010021010101101100011221211010001001011121210122101212112210100100100100022222200002121012222211220112110101010121"),
    14: (90, "121122102221012121122101001001010010221001001011221010121222112112221002100000000022221211010012222220012121012221012000001"),
    18: (122, "000212100222100001121001200101012100010001001011122100122210122210112110000010100022221000212221211201220110021000011012221"),
    19: (96, "101021221221212110022122210000110000010001001011122100122210121212010110000010100022221000212222001212101222101200000101212"),
}

PATCH = frozenset(range(45, 82))
PORTS = (45, 46, 47)
# Each ordered pair (v,w) asserts that v blocks the edge with ends v and w.
FIRST = (
    ((33,35), (36,33), (32,36), (27,32), (33,27), (35,33)),
    ((35,33), (36,35), (41,36), (42,41), (35,42), (33,35)),
)
SECOND = (
    ((41,36), (42,41), (35,42), (37,35), (43,37), (41,43), (36,41)),
    ((36,41), (35,36), (33,35), (36,33), (41,36)),
)
FIRST_LEAVES = (60, 62, 63, 64, 67, 68, 74, 77, 78)
SECOND_LEAVES = (62, 67, 68, 69, 74, 75, 77, 78, 80)


def port_path(facets, start, end, omit):
    """Exact prescribed-end DFS on the 36 surviving patch triangles."""
    live = PATCH - {omit}
    neighbors = {i: frozenset(j for j in live if len(facets[i] & facets[j]) == 2)
                 for i in live}
    masks = {i: sum(1 << j for j in row) for i, row in neighbors.items()}

    def extend(v, unseen):
        if v == end:
            return [v] if not unseen else None
        available = unseen | (1 << v)
        if any((unseen >> w) & 1 and w != end and (masks[w] & available).bit_count() < 2
               for w in live):
            return None
        for w in sorted(neighbors[v]):
            if unseen & (1 << w):
                tail = extend(w, unseen ^ (1 << w))
                if tail is not None:
                    return [v, *tail]
        return None

    path = extend(start, sum(1 << v for v in live - {start}))
    assert path and len(path) == len(set(path)) == len(live) and set(path) == live
    assert all(len(facets[i] & facets[j]) == 2 for i, j in pairwise(path))
    return path


def certify_patch(facets):
    """Check the two implication chains and all paths needed for each port pair."""
    counts = Counter(tuple(sorted(e)) for i in PATCH for e in combinations(facets[i], 2))
    rim = {e for e, count in counts.items() if count == 1}
    assert len(rim) == 3
    assert {i for i in PATCH if any(set(e) <= facets[i] for e in rim)} == set(PORTS)
    rim_vertices = set().union(*rim)
    rows = {}
    for ports in combinations(PORTS, 2):
        leaves, chains = ((SECOND_LEAVES, SECOND) if ports == (45,47)
                          else (FIRST_LEAVES, FIRST))
        paths = {i: port_path(facets, *ports, i) for i in leaves}
        # Each asserted edge belongs to an omittable triangle, and has an
        # alternative host inside the patch. Its blocker must be one endpoint.
        options = {}
        for chain in chains:
            for v, w in chain:
                edge = tuple(sorted((v, w)))
                assert counts[edge] == 2
                leaf = next(i for i in leaves if set(edge) <= facets[i])
                host, = [i for i in PATCH - {leaf} if set(edge) <= facets[i]]
                assert host not in ports
                assert host not in ports and host in paths[leaf][1:-1]
                options[edge] = (leaf, host)
            for (v, w), (t, v2) in pairwise(chain):
                assert v == v2 and v not in rim_vertices and t != w
                assert sum(v in facets[i] for i in PATCH) >= 5
                assert len({v, w, t}) == 3 and frozenset((v,w,t)) not in facets
        assert chains[0][0] == chains[1][-1] == chains[0][-1][::-1] == chains[1][0][::-1]
        rows[ports] = (paths, options)
    return rows


def outer_path(facets, apex):
    disk = {i for i, f in enumerate(facets) if apex not in f}
    assert PATCH <= disk
    outside = disk - PATCH
    graph = {i: {j for j in outside if len(facets[i] & facets[j]) == 2} for i in outside}
    ports = {i: next(j for j in outside if len(facets[i] & facets[j]) == 2)
             for i in (45, 46)}
    graph[-1] = set(ports.values())
    for i in graph[-1]:
        graph[i].add(-1)
    start, code = EXTERIOR[apex]
    path = [start]
    for digit in code:
        path.append(sorted(graph[path[-1]])[int(digit)])
    assert set(path) == set(graph) and len(path) == len(graph)
    at = path.index(-1)
    assert 0 < at < len(path)-1 and {path[at-1], path[at+1]} == set(ports.values())
    return path[:at], path[at+1:], path[at-1] == ports[45]


def rotate(v):
    return (v + 1) % 4 if v < 4 else 4 + (v - 4 + 20) % 80


def repair(points, facets, apex, walk):
    disk = {i for i, f in enumerate(facets) if apex not in f}
    assert set(walk) == disk and len(walk) == len(disk) + 1
    assert all(len(facets[i] & facets[j]) == 2 for i, j in pairwise(walk))
    host, = [i for i, k in Counter(walk).items() if k == 2]
    at = walk.index(host)
    assert 0 < at and at + 3 < len(walk) and walk[at + 2] == host
    leaf = walk[at + 1]
    f, g = facets[host], facets[leaf]
    edge = f & g
    p, = f - g
    q, = g - f
    # Order the old edge by the incoming and outgoing faces of the host.
    x, = edge & facets[walk[at - 1]]
    y, = edge & facets[walk[at + 3]]
    assert x != y

    def det(*labels):
        return orient(*(points[v] for v in labels))

    # The segment pq crosses the plane vxy. Its three barycentric
    # coordinates there have one strict sign precisely for an interior hit.
    assert det(apex, x, y, p) * det(apex, x, y, q) < 0
    cross = [det(p, q, i, j) for i, j in ((apex, x), (x, y), (y, apex))]
    if not (min(cross) > 0 or max(cross) < 0):
        raise ValueError(f"illegal flip for apex {apex}, facets {host}, {leaf}")

    cells = [sorted(facets[i] | {apex}) for i in walk[:at]]
    cells.extend(sorted(t) for t in ((apex, x, p, q), (x, y, p, q), (apex, y, p, q)))
    cells.extend(sorted(facets[i] | {apex}) for i in walk[at + 3:])
    report = check(points, [sorted(f) for f in facets], cells)
    return {"apex": apex, "host": host, "leaf": leaf, "edge": sorted(edge),
            "face_walk": walk, "cells_in_path_order": cells, "verification": report}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    polytope = json.loads((PROBLEM / "hard-instance/polytope.json").read_text())
    points = polytope["vertices"]
    facets = list(map(frozenset, polytope["facets"]))
    indices = {f: i for i, f in enumerate(facets)}
    permutation = [indices[frozenset(map(rotate, f))] for f in facets]
    paths, options = certify_patch(facets)[45, 46]
    saved = json.loads((PROBLEM / "simple/one_steiner84.json").read_text())
    saved_repair = repair(points, facets, saved["apex"], saved["face_walk"])
    records = []
    for original in EXTERIOR:
        before, after, forward = outer_path(facets, original)
        apex = original
        labels = list(range(len(facets)))
        for _ in range(4):
            # Verify geometric legality on this realization for each orbit
            # member separately. The projection proof guarantees a candidate.
            for edge, (leaf, host) in sorted(options.items()):
                f, g = facets[labels[leaf]], facets[labels[host]]
                x, y = sorted(f & g)
                p, = f - g
                q, = g - f
                sides = [orient(points[p], points[q], points[a], points[b])
                         for a,b in ((apex,x),(x,y),(y,apex))]
                if min(sides) <= 0 <= max(sides):
                    continue
                local = paths[leaf]
                full = before + (local if forward else list(reversed(local))) + after
                i = full.index(host)
                walk = [labels[j] for j in full[:i]+[host, leaf]+full[i:]]
                records.append(repair(points, facets, apex, walk))
                break
            else:
                raise ValueError(f"no geometric flip found for apex {apex}")
            apex = rotate(apex)
            labels = [permutation[i] for i in labels]
    assert len({r["apex"] for r in records}) == 16
    if args.output:
        args.output.write_text(json.dumps({"midpoint_repair": saved_repair,
                                          "all_apices": records}) + "\n")
    print(json.dumps([{"apex": r["apex"], "flipped_edge_of_base": r["edge"],
                       "tetrahedra": r["verification"]["tetrahedra"],
                       "intersection_checks": r["verification"]["pairwise_intersections"]}
                      for r in [saved_repair, *records]], indent=2))


if __name__ == "__main__":
    main()
