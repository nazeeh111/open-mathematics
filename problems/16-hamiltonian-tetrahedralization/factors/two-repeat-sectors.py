"""Check a pure one-cell arm, a nonpure opposite arm, and the sector merge."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from runpy import run_path

here = Path(__file__).resolve().parent
oracle = run_path(str(here.parent / "obstruction" / "enumerate.py"))
verify = run_path(str(here.parent / "hard-search" / "verify.py"))["check"]


def cells(names):
    return [tuple(map(int, word)) for word in names.split()]


def run():
    raw = json.loads((here / "trail-sink.json").read_text())["points"]
    # Stack beyond 023 on the ray from 4 through its centroid.
    d = 100000
    pts = [tuple(3*d*x for x in p) for p in raw]
    pts.append(tuple((d+1)*sum(raw[j][i] for j in (0,2,3))-3*raw[4][i] for i in range(3)))
    start = cells("0134 0135 0146 0246 0267 1345 2467 0248 0348 2348")
    u, v = cells("0134 0246")
    leaves = [cells("0135 1345"), cells("0267 2467")]
    arms = [cells("0146"),cells("0348 2348 0248")]
    facets = Counter(f for c in start for f in combinations(c,3))
    assert set(facets.values()) == {1,2}
    boundary = [f for f,n in facets.items() if n==1]
    tets, compatible, _, _ = oracle["complex_data"](pts)
    ids = [tets.index(t) for t in start]
    assert all(j in compatible[i] for i,j in combinations(ids,2))
    orient = oracle["orient"]
    volume = lambda t: abs(orient(*(pts[i] for i in t)))
    assert sum(map(volume,start)) == sum(volume((0,*f)) for f in boundary)
    adj = lambda a,b: len(set(a)&set(b))==3
    routes = [[u,*leaves[0],u], [v,*leaves[1],v], *[[u,*arm,v] for arm in arms]]
    assert all(adj(a,b) for route in routes for a,b in zip(route,route[1:]))
    assert set(start) == set(c for route in routes for c in route)
    for i,left in enumerate(leaves+arms):
        for right in (leaves+arms)[:i]:
            assert not any(adj(a,b) for a in left for b in right)
    assert all({0,4} <= set(c) for c in arms[0])
    assert any(not {0,4} <= set(c) for c in arms[1])
    assert oracle["path_in_dual"](start) is None
    # Merge marked sector 0246 with the pure arm 0146 across 046.
    removed = set(cells("0246 0146"))
    inserted = set(cells("0124 0126 1246"))
    assert sum(map(volume,removed)) == sum(map(volume,inserted))
    path = cells("0135 1345 0134 0348 2348 0248 0124 1246 2467 0267 0126")
    assert set(path) == set(start)-removed | inserted
    verify(pts,boundary,path)
    print("9 vertices; 4 exterior components; 1 pure arm; one merge gives an 11-cell path")

    # Stack on the opposite mixed sector as well. The two mixed H paths
    # now both detour through nonaxis cells, 1469 and 2348.
    pts.append(tuple((d+1)*sum(raw[j][i] for j in (0,1,6))-3*raw[4][i] for i in range(3)))
    start = sorted(set(start)-set(cells("0146")) | set(cells("0149 1469 0469")))
    arms[0] = cells("0149 1469 0469")
    routes = [[u,*leaves[0],u], [v,*leaves[1],v], *[[u,*arm,v] for arm in arms]]
    assert all(adj(a,b) for route in routes for a,b in zip(route,route[1:]))
    assert set(start) == set(c for route in routes for c in route)
    for i,left in enumerate(leaves+arms):
        for right in (leaves+arms)[:i]:
            assert not any(adj(a,b) for a in left for b in right)
    assert all(any(not {0,4} <= set(c) for c in arm) for arm in arms)
    counts = Counter(f for c in start for f in combinations(c,3))
    boundary = [f for f,n in counts.items() if n==1]
    assert set(counts.values()) == {1,2}
    tets, compatible, _, _ = oracle["complex_data"](pts)
    ids = [tets.index(t) for t in start]
    assert all(j in compatible[i] for i,j in combinations(ids,2))
    assert sum(map(volume,start)) == sum(volume((0,*f)) for f in boundary)
    assert oracle["path_in_dual"](start) is None

    # Traverse marked sector 13, intermediate sectors 38 and 82, and
    # marked sector 26 around 04. Cut at ray 8. The two assigned spans
    # 1-to-8 and 8-to-6 are strictly below pi, as certified by their signs.
    for i,j in [(1,3),(3,8),(8,2),(2,6),(1,8),(8,6)]:
        assert orient(pts[0],pts[4],pts[i],pts[j]) > 0
    exterior = {e for f in boundary for e in combinations(f,2)}
    assert {(0,3),(3,4),(0,2),(2,4)} <= exterior and (4,8) not in exterior
    removed = set(cells("0134 0348"))
    inserted = set(cells("0138 0148 1348"))
    assert sum(map(volume,removed)) == sum(map(volume,inserted))
    path = cells("0138 0135 1345 1348 2348 0248 0148 0149 1469 0469 0246 0267 2467")
    assert set(path) == set(start)-removed | inserted
    verify(pts,boundary,path)
    print("10 vertices; 4 exterior components; neither arm pure; first turn gives a 13-cell path")


if __name__ == "__main__":
    run()
