"""Exact controls for preserving clique-freeness in double-edge absorption."""
from itertools import combinations
from double_torso import split
from regular_completion import four_paths


def pair(u,v):
    return tuple(sorted((u,v)))


def truncate(edges,x):
    nbr = sorted(b if a==x else a for a,b in edges if x in (a,b))
    top = max(max(e) for e in edges)
    clique = [x,top+1,top+2,top+3]
    return ([e for e in edges if x not in e] + list(combinations(clique,2))
            + [pair(a,b) for a,b in zip(nbr,clique)])


def check_simple_host(edges):
    assert len(set(edges)) == len(edges)
    verts = sorted({v for e in edges for v in e})
    adj = [set() for v in verts]
    for u,v in edges:
        a,b = verts.index(u),verts.index(v)
        adj[a].add(b)
        adj[b].add(a)
    assert all(len(n)==4 for n in adj)
    assert all(four_paths(adj,i) for i in range(1,len(verts)))
    assert not any(all(pair(a,b) in edges for a,b in combinations(four,2))
                   for four in combinations(verts,4))


def absorb(edges):
    repeated, = [e for e in set(edges) if edges.count(e)>1]
    region = set(repeated)
    triangles = 0
    while True:
        boundary = [(a,b) if a in region else (b,a)
                    for a,b in edges if (a in region)!=(b in region)]
        if not boundary:
            break
        assert len(boundary)==4
        inside,outside = zip(*boundary)
        assert max(inside.count(a) for a in inside)<=2
        twin = next((v for v in outside if outside.count(v)>=2),None)
        if twin is not None:
            region.add(twin)
            continue
        triangle = next((t for t in combinations(outside,3)
                         if all(pair(a,b) in edges for a,b in combinations(t,2))),None)
        if triangle is not None:
            region.update(triangle)
            triangles += 1
            continue
        q = [pair(min(region) if a in region else a,min(region) if b in region else b)
             for a,b in edges if not (a in region and b in region)]
        check_simple_host(q)
        break
    return triangles


if __name__=='__main__':
    base = [(a,b) for a in range(4) for b in range(4,8)]
    for depth in range(1,5):
        base = truncate(base,0)
        assert absorb(split(base,0))==depth
    print('Checked one through four successive triangle absorptions and their final hosts.')
