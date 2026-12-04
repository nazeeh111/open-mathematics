"""Two mixed cycles separated by a triangular section with two flat rim sides."""
from itertools import combinations
from pathlib import Path
from runpy import run_path
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root))
geometry = run_path(str(root / "two-plane-join.py"))
gluing = run_path(str(root / "gluing/assemble.py"))

u, a, b, c, d, e, f, h, k = range(9)
points = [(0,0,0), (0,-20,20), (0,20,20), (-10,10,10), (-10,-10,10),
          (10,10,10), (10,-10,10), (-8,0,19), (8,0,19)]
seam = frozenset((u,a,b))


def chamber(rim, tip):
    return [frozenset((pole,r,s)) for r,s in zip(rim,rim[1:]+rim[:1])
            for pole in (u,tip)]


def cap_pair(cycle):
    i, = (i for i,t in enumerate(cycle) if seam <= t)
    return {cycle[i-1]&seam, cycle[(i+1)%len(cycle)]&seam}


left, right = chamber([a,b,c,d], h), chamber([a,b,e,f], k)
triangles = (set(left) | set(right)) - {seam}
quads = {frozenset((u,a,d,f)), frozenset((u,b,c,e))}
expected = {g for g in triangles if not any(g < q for q in quads)} | quads
hull = set(map(frozenset, geometry["supports"](points)))
assert hull == expected
edges = {edge for s,t in combinations(hull,2) if len(edge := s&t) == 2}
assert not ({frozenset((u,a)),frozenset((u,b))} & edges)
vertices = set(range(9))
for removed in combinations(vertices,2):
    live = vertices-set(removed)
    reached = {min(live)}
    while True:
        more = {v for edge in edges if edge&reached for v in edge if v in live}
        if more <= reached:
            break
        reached |= more
    assert reached == live
inner = vertices - set().union(*(g for g in hull if u in g))
assert inner == {h,k} and frozenset(inner) not in edges

# The u-cone splits along uab into two ordinary pole cycles.
ordinary = []
for faces in (left,right):
    cells = [g|{u} for g in faces if u not in g]
    ordinary.append(next(gluing["traversal"](cells,True)))
assert all(len(cycle)==4 for cycle in ordinary)
assert cap_pair(ordinary[0]) == cap_pair(ordinary[1]) == {seam-{a},seam-{b}}
# Change the right cap pair by pulling at a rim vertex, then flip the seam.
rim_cells = [g|{a} for g in right if a not in g]
alternate = next(gluing["traversal"](rim_cells,True))
assert cap_pair(alternate) != cap_pair(ordinary[0])
path = gluing["splice"](ordinary[0], alternate, seam, True)
assert path and len(path)==9 and len(path[-1]&path[0])==3
geometry["verify"](points,path)
print("9 vertices, 2 flat seam sides, 2 isolated inner vertices, 2 four-cell chambers, 9-cell cycle")

# Flatten the opposite seam side ab into a true facet of the base disk.
flat_points = points[:h] + [(-8,0,20), (8,0,20)]
base_quad = frozenset((a,b,h,k))
flat_hull = set(map(frozenset, geometry["supports"](flat_points)))
assert flat_hull == (hull - {seam-{u}|{h}, seam-{u}|{k}}) | {base_quad}
flat_edges = {s&t for s,t in combinations(flat_hull,2) if len(s&t)==2}
assert frozenset((a,b)) not in flat_edges and frozenset((h,k)) not in flat_edges
assert vertices - set().union(*(g for g in flat_hull if u in g)) == {h,k}

def opened(cycle):
    i, = (i for i,c in enumerate(cycle) if seam <= c)
    return cycle[i+1:] + cycle[:i]

def fan_volume(cells):
    return sum(abs(geometry["det"](*(flat_points[i] for i in sorted(cell))))
               for cell in cells)

old = [seam|{h},seam|{k}]
new = [frozenset((u,h,k,rim)) for rim in (a,b)]
assert fan_volume(old) == fan_volume(new) > 0
# The new owner at ua joins the two ua ends and the new owner at ub joins
# the two ub ends. Orient the chamber paths alternately across those owners.
host, child = map(opened,ordinary)
if not {u,a} <= host[0]:
    host.reverse()
if not {u,b} <= child[0]:
    child.reverse()
flat_cycle = [new[0], *host, new[1], *child]
assert len(flat_cycle)==8 and len(flat_cycle[-1]&flat_cycle[0])==3
geometry["verify"](flat_points,flat_cycle)
print("3 flat seam sides, equal chamber contacts, 2-to-2 diagonal switch, 8-cell cycle")
