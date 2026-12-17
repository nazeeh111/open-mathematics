"""Exact coordinates, hull tests and independent mesh verification for the examples."""
from collections import Counter, defaultdict
from itertools import combinations


def sides(t):
    return zip(t, t[1:]+t[:1])


def sign(p, a, b, c, d):
    x, y, z = p[a]
    A, B, C = p[b]
    D, E, F = p[c]
    G, H, I = p[d]
    return ((A-x)*((E-y)*(I-z)-(F-z)*(H-y))
            + (B-y)*((F-z)*(G-x)-(D-x)*(I-z))
            + (C-z)*((D-x)*(H-y)-(E-y)*(G-x)))


def data(h, flat=False):
    assert h >= 1
    scale = 16**h
    denom = 64*scale**2
    # The common coordinate multiplier is scale*denom. The x and y
    # coordinates in the original horizontal plane are scaled by 2 and
    # 2/sqrt(3), respectively.
    b = [(2,0),(1,1),(-1,1),(-2,0),(-1,-1),(1,-1)]
    xy = [(scale*x,scale*y) for x,y in b]
    pts = []
    disk = []
    for layer in range(h+1):
        z = 3**layer * 16**(h-layer)
        u = len(pts)
        for i,(x,y) in enumerate(xy):
            lift = int(layer==h and i%2==1 and (not flat or i!=1))
            pts.append((denom*x,denom*y,z*denom+lift))
        if layer==h:
            break
        for i in range(6):
            v = u+i
            w = u+(i+1)%6
            disk.extend([(v,w,v+6),(w,w+6,v+6)])
        assert all((x+v)%4 == (y+w)%4 == 0 for (x,y),(v,w) in sides(xy))
        xy = [((x+v)//4,(y+w)//4) for (x,y),(v,w) in sides(xy)]
    disk.append((u,u+2,u+4))
    disk.extend((u+i,u+i+1,u+(i+2)%6) for i in (0,2,4))
    p = len(pts)
    pts.append((0,0,4*scale*denom))
    return pts,disk,[(i,(i+1)%6,p) for i in range(6)]


def hull(pts, disk, cap, flat):
    n = len(pts)
    boundary = disk+cap
    edges = Counter(tuple(sorted(e)) for t in boundary for e in sides(t))
    assert len(edges) == 3*n-6 and set(edges.values()) == {2}
    assert set(x for t in boundary for x in t)==set(range(n))
    assert len(set(map(frozenset,boundary)))==2*n-4
    faces = defaultdict(list)
    for t in boundary:
        vals = [sign(pts,*t,j) for j in range(n)]
        assert min(vals)==0<max(vals) or min(vals)<0==max(vals)
        tight = tuple(i for i,x in enumerate(vals) if not x)
        faces[tight].append(t)
    assert Counter(map(len,faces))==Counter({3:2*n-4-2*int(flat),4:int(flat)})
    for f,r in faces.items():
        if len(f)==3:
            assert len(r)==1
            continue
        a,b,c,d=f
        assert f==(n-7,n-6,n-5,n-3)
        assert set(map(frozenset,r))=={frozenset([a,b,c]),frozenset([a,c,d])}
        # Check the boundary order and convexity, using the first two coordinates.
        def orient(i,j,k):
            x,y,_=pts[i]
            s,t,_=pts[j]
            u,v,_=pts[k]
            return (s-x)*(v-y)-(t-y)*(u-x)
        assert all(orient(*z)>0 for z in combinations(f,3))
    return faces


def check_order(pts, boundary, facets, cycle):
    """Independently select a compatible apex and verify the actual tetrahedra."""
    labels = [frozenset(t) for t in boundary]
    n = len(pts)
    assert sorted(cycle)==list(range(len(boundary)))
    assert all(len(labels[x]&labels[y])==2 for x,y in sides(cycle))
    for v in range(n):
        if any(v in f and any(v not in t for t in pieces)
               for f,pieces in facets.items()):
            continue
        starts = [j for i,j in sides(cycle) if v in labels[i] and v not in labels[j]]
        if len(starts)!=1:
            continue
        offset = cycle.index(starts[0])
        strip = [labels[i] for i in cycle[offset:]+cycle[:offset] if v not in labels[i]]
        cells = [t|{v} for t in strip]
        assert len(cells)==len(set(cells))
        assert all(len(a&b)==3 for a,b in zip(cells,cells[1:]))
        bd = defaultdict(list)
        volume=0
        for t in cells:
            q = abs(sign(pts,*sorted(t)))
            assert q>0
            volume+=q
            for x in t:
                f=t-{x}
                bd[f].append(sign(pts,*sorted(f),x))
        assert set(labels)=={f for f,z in bd.items() if len(z)==1}
        assert all(len(z)==1 or len(z)==2 and z[0]*z[1]<0 for z in bd.values())
        assert volume==sum(abs(sign(pts,*z,n-1)) for z in boundary)
        return v,[sorted(t) for t in cells]
    raise AssertionError('No compatible leaf interval')


def attach_ring(disk, walks):
    """The paths start and end on the specified side contacts of the hexagon."""
    m=len(disk)
    uses = [set() for i in range(m+6)]
    def edge(i,j):
        assert i!=j and j not in uses[i]
        uses[i].add(j)
        uses[j].add(i)
    lost=set()
    for (a,b),walk in walks:
        assert (a-b)%6 in (1,5)
        for k,i in [(a,walk[0]),(b,walk[-1])]:
            assert {k,(k+1)%6}<=set(disk[i])
            edge(m+k,i)
        lost.add(frozenset([a,b]))
        for i,j in zip(walk,walk[1:]):
            edge(i,j)
    for k in range(6):
        j=(k+1)%6
        if frozenset([k,j]) not in lost:
            edge(m+k,m+j)
    assert all(len(x)==2 for x in uses)
    path=[0,min(uses[0])]
    while len(path)<len(uses):
        k,=uses[path[-1]]-{path[-2]}
        path.append(k)
    assert sorted(path)==list(range(len(uses))) and 0 in uses[path[-1]]
    return path
