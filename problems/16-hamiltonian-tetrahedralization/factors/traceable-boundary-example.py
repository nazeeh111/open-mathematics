"""Construct a facet-covering set of non-endpoints on a traceable 66-vertex sphere."""
import argparse
import json
from itertools import combinations
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
local_path = run_path(str(ROOT / "degree4/deletion84.py"))["local_path"]
mckay_sphere = run_path(str(ROOT / "hard-instance/generate.py"))["mckay_sphere"]

# Primal triangles of zero-based record 33 of planarcubic_aedge_24.pc.
# Facet order agrees with the source cubic nodes. All properties needed here
# are verified below directly on this small sphere.
TRANSIT = [
    (0,1,2), (0,1,3), (1,2,4), (0,2,5), (0,3,6), (1,3,7), (1,4,7), (2,4,8),
    (2,5,8), (0,5,6), (3,6,9), (3,7,9), (4,7,8), (5,6,8), (6,8,9), (7,9,10),
    (7,8,11), (8,9,12), (9,10,13), (7,10,11), (8,11,12), (9,12,13), (10,11,13), (11,12,13),
]


def terminal():
    tri, _ = mckay_sphere()
    result = dict(enumerate(map(frozenset, tri)))
    for node, tip in [(10, 21), (24, 22)]:
        old = result.pop(node)
        for side in combinations(sorted(old), 2):
            result[max(result) + 1] = frozenset((*side, tip))
    return result


def profile(sphere, cap):
    keys = sorted(set(sphere) - {cap})
    rows = tuple(tuple(j for j, w in enumerate(keys)
                       if w != v and len(sphere[w] & sphere[v]) == 2) for v in keys)
    ports = [v for v in keys if len(sphere[v] & sphere[cap]) == 2]
    assert len(ports) == 3
    def path(a, b):
        route = local_path(rows, keys.index(a), keys.index(b))
        return [keys[i] for i in route] if route else None
    return keys, ports, path


def build():
    end = terminal()
    end_keys, end_ports, end_path = profile(end, 17)
    assert not any(end_path(a, b) for a, b in combinations(end_ports, 2))
    ends = {v for v in end_keys if v != 21 and end_path(21, v)}
    bad = set(end_keys) - ends
    assert set.union(*(set(end[v]) for v in bad)) == set.union(*(set(t) for t in end.values()))
    end_route = end_path(21, min(ends))

    mid = dict(enumerate(map(frozenset, TRANSIT)))
    _, mid_ports, mid_path = profile(mid, 18)
    assert sorted(mid_ports) == [15, 21, 22]
    assert [pair for pair in combinations(mid_ports, 2) if mid_path(*pair)] == [(15, 21)]
    mid_route = mid_path(15, 21)

    # The four coarse facets f,g,x,y are respectively opposite vertices 0,1,2,3.
    # In each row give the fine port facing each adjacent coarse face.
    other = sorted(set(end_ports) - {21})
    exterior = [{1: other[0], 2: 21, 3: other[1]},
                {0: other[0], 2: other[1], 3: 21},
                {0: 15, 1: 22, 3: 21},
                {0: 22, 1: 21, 2: 15}]
    facets = []
    index = {}
    forbidden = set()
    next_vertex = 4
    sites = []
    for site, (sphere, cap) in enumerate([(end, 17), (end, 17), (mid, 18), (mid, 18)]):
        labels = {}
        for neighbor, port in exterior[site].items():
            opposite, = sphere[cap] - sphere[port]
            labels[opposite] = neighbor
        assert len(set(labels.values())) == 3
        for v in sorted(set.union(*(set(t) for t in sphere.values())) - set(labels)):
            labels[v] = next_vertex
            next_vertex += 1
        for v in sorted(set(sphere) - {cap}):
            index[site, v] = len(facets)
            if site >= 2 or v in bad:
                forbidden.add(len(facets))
            facets.append(sorted(labels[i] for i in sphere[v]))
        sites.append(dict(core_site=site, cap=cap,
                          ports_to_core=exterior[site], vertex_map=labels,
                          facet_map={v: index[site, v] for v in sorted(set(sphere) - {cap})}))
    route = [(0, end_route[::-1]), (2, mid_route), (3, mid_route), (1, end_route)]
    path = [index[site, i] for site, piece in route for i in piece]
    assert len(facets) == 128 and next_vertex == 66
    assert sorted(path) == list(range(len(facets)))
    assert all(len(set(facets[a]) & set(facets[b])) == 2 for a, b in zip(path, path[1:]))
    assert len(set.union(*(set(facets[d]) for d in forbidden))) == next_vertex
    cover = set()
    uncovered = set(range(next_vertex))
    while uncovered:
        d = max(sorted(forbidden - cover), key=lambda d: len(uncovered.intersection(facets[d])))
        cover.add(d)
        uncovered -= set(facets[d])
    for d in sorted(cover):
        if set.union(*(set(facets[i]) for i in cover - {d})) == set(range(next_vertex)):
            cover.remove(d)
    return dict(facets=facets, path=path, nonendpoints=sorted(forbidden), cover=sorted(cover), sites=sites)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--json", type=Path, help="write facets, path, nonendpoints and selected cover")
    args = parser.parse_args()
    result = build()
    if args.json:
        args.json.write_text(json.dumps(result, separators=(",", ":")) + "\n")
    print("66 vertices, 128 triangular facets; Hamilton path length", len(result["path"]))
    print(len(result["nonendpoints"]), "nonendpoints;", len(result["cover"]), "in selected cover")
