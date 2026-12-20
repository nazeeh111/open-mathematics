"""Construct three different internal seam visits on each of two exact pieces."""
import argparse
import json
from itertools import combinations
from math import gcd

from routes import HERE, SIX, choose, inspect, ring


def pieces():
    # Boundary of a capped, triangulated hexagon with a quadrilateral facet.
    saved = json.loads((HERE.parent / "hexagon/h1q.json").read_text())
    yield "annulus", saved["points"], saved["disk"]
    # Opposite chords cut off two pairs. The planes of 012 and 026 coincide.
    p = [[2,0,0],[1,1,1],[-1,1,0],[-2,0,0],[-1,-1,2],[1,-1,0],
         [0,0,-1],[0,0,20]]
    d = [[0,1,2],[3,4,5],[0,2,6],[2,3,6],[3,5,6],[5,0,6]]
    yield "opposite", p, d


def volume(a,b,c,d):
    (i,j,k),(l,m,n),(x,y,z) = [[r-s for r,s in zip(v,a)] for v in [b,c,d]]
    return (i*m-l*j)*z + (l*k-i*n)*y + (j*n-m*k)*x


def step(p, tri, f, base):
    """Move out from the centroid along a rational ray. Clear denominators."""
    assert f in tri
    poles = []
    for t in tri+[base]:
        v = [p[j] for j in sorted(t)]
        w = next(z for z in p if volume(*v,z))
        poles.append((t, v, w))
    a,b,c = [p[i] for i in sorted(f)]
    k = 2
    for _ in range(80):
        # Choose an interior direction even when a base vertex lies in f.
        center = [sum(z) for z in zip(*p)]
        q = [(k+1)*len(p)*(x+y+z)-3*t for x,y,z,t in zip(a,b,c,center)]
        den = 3*k*len(p)
        cover = True
        for t,v,w in poles:
            if t == base:
                target = -1
            else:
                target = -1 if t == f else 1
            o = [q[j]-(den-1)*v[0][j] for j in range(3)]
            if volume(*v,o)*volume(*v,w)*target <= 0:
                cover = False
                break
        if cover:
            u = len(p)
            tri = [t for t in tri if t != f]+[sorted([i,j,u]) for i,j in combinations(f,2)]
            lifted = [[den*t for t in v] for v in p]+[q]
            div = gcd(*(a for v in lifted for a in v))
            return [[v//div for v in x] for x in lifted],tri
        k *= 2
    raise ValueError("no stacking point")


def order(disk, ch, i):
    # Removing links i and j also removes the spoke i+2 from the tour.
    j = (i+(4 if {i,(i+3)%6} <= ch else 3))%6
    paths = choose(disk,[ring(i),ring(j)])
    middle = {}
    for (a,b),w in paths:
        if (a+1)%6 != b:
            a,b,w = b,a,w[::-1]
        middle[a] = w
    tour = []
    for u in SIX:
        tour.append(len(disk)+u)
        tour.extend(middle.get(u,[]))
    return tour


def make(name, points, d, request):
    n = len(points)
    ch = inspect(d)
    cap = [sorted(ring(i)|{n-1}) for i in SIX]
    f = cap[0]
    sphere = [sorted(t) for t in d]+cap
    i = {"right":0, "spoke":4, "left":5}[request]
    # A prescribed deletion at node zero. For the exceptional chords
    # the chosen second pair can change, while that deletion still holds.
    cycle = order(d, ch, i)
    assert cycle[0] == len(d)
    body = [sorted(sphere[k]+[n]) for k in cycle[1:]]
    faces = [sorted(set(c) & (set(f)|{n})) for c in (body[0],body[-1])]
    assert all(len(s) == 3 for s in faces)
    p, boundary = step(points,sphere,f,f)
    for face in faces:
        p,boundary = step(p,boundary,face,f)
    first,last = [sorted(s+[n+k]) for k,s in enumerate(faces,1)]
    return dict(name=name, omitted=request, points=p, disk=d,
                cycle=cycle, host=[first,f+[n],last], path=[first]+body+[last])


def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--emit", action="store_true")
    opts = arg.parse_args()
    data = [make(name,p,t,r) for name,p,t in pieces() for r in ("left","right","spoke")]
    path = HERE / "seams.json"
    encoded = json.dumps(data,sort_keys=True,separators=(",",":"))+"\n"
    if opts.emit:
        path.write_text(encoded)
    else:
        assert encoded == path.read_text()
    for row in data:
        print(row["name"],row["omitted"],len(row["points"]),"vertices",
              len(row["path"]),"tetrahedra")


if __name__ == "__main__":
    main()
