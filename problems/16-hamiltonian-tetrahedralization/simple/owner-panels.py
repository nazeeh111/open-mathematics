"""Exact local building blocks for the disjoint-panel construction."""
import argparse
from math import gcd
from fractions import Fraction as F
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path
import sys

ROOT = Path(__file__).resolve().parents[1]
geo = run_path(str(ROOT / "hard-instance/generate.py"))
orient = geo["orient"]
sys.path.insert(0,str(ROOT/"gluing"))
from family import stack


def det(a,b,c):
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3]-b[(i+2)%3]*c[(i+1)%3]) for i in range(3))


def normal(points, f):
    a,b,c = (points[i] for i in f)
    u,v = [tuple(p-q for p,q in zip(t,a)) for t in (b,c)]
    return tuple(u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3] for i in range(3))


def strict(points, facets):
    for f in facets:
        a,b,c = (points[i] for i in f)
        signs = [orient(a,b,c,p) for i,p in enumerate(points) if i not in f]
        if min(signs) <= 0 <= max(signs):
            return False
    return True


def check_host_cap():
    """All relative stacking heights are checked on one affine parent."""
    points = [(F(0),F(0),F(0)), (F(1),F(0),F(0)), (F(0),F(1),F(0))]
    for face,step in [((0,1,2),1), ((1,2,3),F(1,10)), ((2,3,4),F(1,100))]:
        v = [sum(points[a][j] for a in face)/3 for j in range(3)]
        v[2] += step
        points.append(tuple(v))
    shell = [(0,1,2),(0,1,3),(0,2,3),(1,2,4),(1,3,4),(2,3,5),(2,4,5),(3,4,5)]
    assert strict(points, shell)


def cramer_ratio(rows):
    """Safe transversality for three L1-normalized panel normals."""
    face_sum = sum(abs(u[(i+1)%3]*v[(i+2)%3] - u[(i+2)%3]*v[(i+1)%3])
                   for u,v in combinations(rows,2) for i in range(3))
    return F(abs(det(*rows)), 2*face_sum) if face_sum else F(0)


def host(k, panel_count=None):
    check_host_cap()
    needed = k + k*(k-1) + 1
    if panel_count is not None:
        if panel_count < needed:
            raise ValueError(f"need at least {needed} host panels")
        needed = panel_count
    s = (needed+3)//4
    ring = []
    for quadrant in range(4):
        for j in range(s):
            t = F(j,s)
            x,y = (1-t*t)/(1+t*t), 2*t/(1+t*t)
            for _ in range(quadrant):
                x,y = -y,x
            ring.append((x,y))
    n = len(ring)
    base = [(F(0),F(0),F(1)), (F(0),F(0),F(-1))]
    for (a,b),(c,d) in zip(ring,ring[1:]+ring[:1]):
        base.append(((d-b)/(a*d-b*c),(a-c)/(a*d-b*c),F(0)))
    top = [(0,2+(i-1)%n,2+i) for i in range(n)]
    bottom = [(1,*f[1:]) for f in top]
    delta = F(1)
    while True:
        points = list(base)
        facets = bottom+top[needed:]
        panels = []
        for a,b,c in top[:needed]:
            added = []
            for f,step in [((a,b,c),1), ((b,c,len(points)),F(1,10)),
                           ((c,len(points),len(points)+1),F(1,100))]:
                p = [sum((points[v][i] for v in f),F(0))/3 for i in range(3)]
                p[2] += delta*step
                added.append(len(points))
                points.append(tuple(p))
            x,y,z = added
            panels.append((x,y,z))
            facets.extend([(a,b,x),(a,c,x),(b,c,y),(b,x,y),(c,x,z),(c,y,z),(x,y,z)])
        norms = [normal(points,f) for f in panels]
        scaled = [tuple(x/sum(map(abs,row)) for x in row) for row in norms]
        gap = F(1, 100*n**3)
        pooled = needed == 2*(k*k+1)
        if (all(abs(det(*rows)) >= gap and (not pooled or cramer_ratio(rows) >= F(1, 1000*n*n))
                for rows in combinations(scaled,3)) and strict(points,facets)):
            assert len(set().union(*map(set,panels))) == 3*needed
            cycle = [frozenset((*f,1)) for f in top]
            for (a,b,c),(x,y,z) in zip(top,panels):
                for face,tip in [((a,b,c),x),((b,c,x),y),((c,x,y),z)]:
                    stack(cycle,frozenset(face),tip)
            assigned = []
            for face in panels:
                j, = (i for i,t in enumerate(cycle) if set(face)<=t)
                common, = set(face) & cycle[j-1] & cycle[(j+1)%len(cycle)]
                q = next(v for v in face if v != common)
                assigned.append((q,*(v for v in face if v != q)))
            return points,facets,assigned
        delta /= 2


def panel(n):
    if n < 1 or n%2 != 1:
        raise ValueError("positive odd grid side required")
    q,b,c = range(3)
    def idx(i,j):
        return 3+j*(n+1)+i
    grid_cells = [(i,j) for j in reversed(range(n))
                  for i in (range(n) if (n-1-j)%2 == 0 else reversed(range(n)))]
    sides = {(0,-1):0,(1,0):1,(0,1):2,(-1,0):3}
    roof, delta = [], {}
    xy = [(6*n,8*n),(-9*n,n),(n,-8*n)]
    xy.extend((2*i-n,2*j-n) for j in range(n+1) for i in range(n+1))
    for t,(i,j) in enumerate(grid_cells):
        corners = [idx(i,j),idx(i+1,j),idx(i+1,j+1),idx(i,j+1)]
        src = grid_cells[t-1] if t else (i-1,j)
        dst = grid_cells[t+1] if t+1 < n*n else (i,j-1)
        a,bside = [sides[(v-i,w-j)] for v,w in (src,dst)]
        ends = [{corners[l],corners[(l+1)%4]} for l in (a,bside)]
        for sign, pieces in [(1,[(0,1,2),(0,2,3)]),(-1,[(0,1,3),(1,2,3)])]:
            triangles = [tuple(corners[h] for h in piece) for piece in pieces]
            if ends[0] <= set(triangles[1]):
                triangles.reverse()
            if all(e <= set(f) for e,f in zip(ends,triangles)):
                roof.extend(triangles)
                delta[i,j] = sign
                break
        else:
            raise AssertionError("no diagonal routes the two contacts")
    west = [(b,idx(0,j),idx(0,j+1)) for j in reversed(range(n))]
    south = [(c,idx(i,0),idx(i+1,0)) for i in range(n)]
    nw,sw,se = idx(0,n),idx(0,0),idx(n,0)
    rim = west + [(b,c,sw)] + south
    facets = [*roof,*rim,(q,b,nw),(c,q,se),(q,b,c)]
    facets.extend((q,idx(n,j),idx(n,j+1)) for j in range(n))
    facets.extend((q,idx(i,n),idx(i+1,n)) for i in range(n))
    cycle = [frozenset((*f,q)) for f in roof+rim[::-1]]
    assert set(cycle) == {frozenset((*f,q)) for f in facets if q not in f}
    assert all(len(a&bcell)==3 for a,bcell in pairwise(cycle+cycle[:1]))
    # A discrete double integral chooses the diagonal signs, while the
    # separable strictly concave part retains square edges.
    W = [[0 for _ in range(n+1)] for _ in range(n+1)]
    for j in range(n):
        for i in range(n):
            W[j+1][i+1] = W[j][i+1]+W[j+1][i]-W[j][i]+delta[i,j]
    D = 100*(n+1)**2
    H = 10*D*(n+1)**2
    while True:
        heights = [0,0,0]+[H-D*(i*i+j*j)+W[j][i] for j in range(n+1) for i in range(n+1)]
        points = [(*pt,z) for pt,z in zip(xy,heights)]
        if strict(points,facets):
            return points,facets,roof,cycle
        H *= 2


def template():
    fs,_ = geo["mckay_sphere"]()
    edges = geo["incidence"](fs)
    pts = geo["lift"](fs,edges,geo["barycentric_embedding"](fs,edges))
    if sum(p[2] for p in pts) < 0:
        pts = [(x,y,-z) for x,y,z in pts]
    assert all(pts[i][2]>0 for i in range(len(pts)) if i not in fs[0])
    assert strict(pts,fs)
    for i,(x,y,_) in enumerate(pts):
        if i not in fs[0]:
            assert x>0 and y>0 and x+y<1
    graph = {frozenset(e) for f in fs for e in combinations(f,2)}
    assert not any(all(frozenset((v,u)) in graph for u in f)
                   for f in fs for v in range(len(pts)) if v not in f)
    return pts,fs


def shapes():
    """The four roof-triangle embeddings into the unit SW-SE-NE-NW square."""
    square = [(0,0),(1,0),(1,1),(0,1)]
    return [[square[i] for i in tri] for tri in [(0,1,2),(0,2,3),(0,1,3),(1,2,3)]]


def footprint(p,tri):
    """Map a template xy position to the matching oriented planar triangle."""
    a,b,c = tri
    return tuple(a[j]+p[0]*(b[j]-a[j])+p[1]*(c[j]-a[j]) for j in range(2))


def footprint_directions():
    """All unoriented primitive integer directions before the host affine map."""
    points,fs = template()
    result = set()
    for tri in shapes():
        xy = [footprint(p,tri) for p in points]
        for f in fs[1:]:
            a,b,c = (xy[i] for i in f)
            assert (b[0]-a[0])*(c[1]-a[1]) != (b[1]-a[1])*(c[0]-a[0])
            for i,j in combinations(f,2):
                x,y = (xy[i][t]-xy[j][t] for t in (0,1))
                u,v = x.numerator*y.denominator,y.numerator*x.denominator
                d = gcd(u,v) * (-1 if u<0 or (u==0 and v<0) else 1)
                result.add((u//d,v//d))
    return sorted(result)


def check_grid_footprints(points,roof,n):
    catalogue = shapes()
    for f in roof:
        xy = [points[i][:2] for i in f]
        origin = [min(v[d] for v in xy) for d in (0,1)]
        shape = [tuple(F(v[d]-origin[d],2) for d in (0,1)) for v in xy]
        assert shape in catalogue
    # In normalized panel xy all edges and triangles are copies of these
    # fixed shapes with scale 2/n. Attachment vertices are fresh per face.
    assert len(roof)==2*n*n
    pts,faces=template()
    cap=list(faces[0])
    others=sorted(set(range(len(pts)))-set(cap))
    next_id=len(points)
    private={}
    final_edges=set()
    for cell,f in enumerate(roof):
        labels=dict(zip(cap,f))
        labels.update(zip(others,range(next_id,next_id+len(others))))
        private.update((labels[i],cell) for i in others)
        next_id+=len(others)
        for tri in faces[1:]:
            final_edges.update(tuple(sorted((labels[i],labels[j]))) for i,j in combinations(tri,2))
    for a,b in final_edges:
        if a in private and b in private:
            assert private[a]==private[b]
        elif a in private:
            assert b in roof[private[a]]
        elif b in private:
            assert a in roof[private[b]]


if __name__ == "__main__":
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument("--owners",type=int,default=3)
    arg.add_argument("--side",type=int,default=5)
    args = arg.parse_args()
    points,faces,holes = host(args.owners)
    xyz,fs,roof,cyc = panel(args.side)
    tp,tf = template()
    check_grid_footprints(xyz,roof,args.side)
    print(f"{len(footprint_directions())} fixed primitive in-panel footprint directions.")
    print(f"{len(holes)} disjoint strict host panels, all normal triples independent; "
          f"{len(points)} host vertices.")
    print(f"{len(roof)} grid triangles in a {len(fs)}-facet capped panel. "
          f"Cap pole q yields a {len(cyc)}-cell cycle. "
          f"Each grid triangle accepts a {len(tf)-1}-triangle rational convex cap.")
