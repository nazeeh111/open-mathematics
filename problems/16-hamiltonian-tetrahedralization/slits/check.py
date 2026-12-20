"""Replay a triangular insertion with exact rational arithmetic.
Pair intersection test adapted from ../turns/check.py.
The builder and its graph and drawing routines are not imported.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations
from json import loads
from math import prod
from pathlib import Path

if not __debug__:
    raise RuntimeError("Use an interpreter with assertions enabled.")


def inspect(row):
    pts = row["points"]
    assert len(pts)==26
    assert all(len(v)==4 and all(type(x) is int for x in v) and v[-1]>0 for v in pts)
    p = [tuple(Fraction(x,w) for x in (a,b,c)) for a,b,c,w in pts]
    assert len(set(p))==len(p)
    perms = [(u,(-1)**sum(a>b for a,b in combinations(u,2)))
             for u in permutations(range(4))]

    @cache
    def det(*t):
        return sum(sign*prod(pts[i][j] for i,j in zip(t,u)) for u,sign in perms)

    def facets(vertices):
        ans = set()
        for t in combinations(sorted(vertices),3):
            a = {v:det(*t,v) for v in vertices}
            lo,hi = min(a.values()),max(a.values())
            assert lo < hi  # also excludes collinear triples
            if lo*hi == 0:
                ans.add(frozenset(i for i in a if not a[i]))
        for v in vertices:
            # The intersection of tight facets is a singleton.
            assert set.intersection(set(vertices),*(set(f) for f in ans if v in f)) == {v}
        return ans

    @cache
    def partition(s):
        # A minimal dependence has four coplanar points or five points
        # with no dependent four. Signed minors give its two parts.
        r = len(s)
        pad = ()
        if r == 4:
            if det(*s):
                return None
            h = next(i for i in range(len(p)) if det(*s[:3],i))
            pad = (h,)
        a = [(-1)**i*det(*(s[:i]+s[i+1:]+pad)) for i in range(r)]
        if 0 in a:
            return None
        assert all(sum(c*pts[v][k] for c,v in zip(a,s)) == 0 for k in range(4))
        pos = {v for v,c in zip(s,a) if c > 0}
        assert 2 <= len(pos) <= r-2
        return pos,set(s)-pos

    def volume(t):
        return Fraction(abs(det(*sorted(t))),prod(pts[i][-1] for i in t))

    def mesh(vertices, data, path=True):
        hull = facets(vertices)
        cells = list(map(frozenset,data))
        assert len(set(cells)) == len(cells)
        assert set().union(*cells) == set(vertices)
        table = defaultdict(list)
        total = 0
        for t in cells:
            assert len(t) == 4 and det(*sorted(t))
            total += volume(t)
            for i in t:
                table[t-{i}].append(det(*sorted(t-{i}),i))
        assert all(len(a)==1 or len(a)==2 and a[0]*a[1]<0 for a in table.values())
        bd = {t for t in table if len(table[t])==1}
        assert all(sum(t <= f for f in hull)==1 for t in bd)
        for f in hull:
            assert 3 <= len(f) <= 4
            triangles = [t for t in bd if t <= f]
            assert len(triangles) == len(f)-2
            if len(f) == 4:
                s,t = triangles
                i,j = sorted(s&t)
                a, = s-t
                b, = t-s
                u = next(x for x in vertices if x not in f)
                assert det(i,j,a,u)*det(i,j,b,u) < 0
        assert total == sum(volume([*t,min(vertices)]) for t in bd)
        for a,b in combinations(cells,2):
            for k in [4,5]:
                for q in combinations(sorted(a|b),k):
                    disjoint = partition(q)
                    if disjoint:
                        e,f = disjoint
                        assert not (e <= a and f <= b or f <= a and e <= b)
        if path:
            assert all(len(a&b)==3 for a,b in zip(cells,cells[1:]))
        return cells,hull,bd

    T, support = graph_checks(row)
    apex = 23
    rim = frozenset(T[row["root"]])
    small = set(range(23))
    large = set(range(26))
    tri = list(map(frozenset,T))
    flat = frozenset(row["flat"])
    assert flat == {12,20}
    halves = [t for t in tri if flat<=t]
    assert len(halves)==2
    four = halves[0]|halves[1]
    assert len(four)==4 and four<=support
    old = facets(small)
    assert old == (set(tri)-set(halves))|{four}
    # Only the root can be seen from the apex. Test all loose stars.
    assert rim in old
    for t in tri:
        witness = next(i for i in small-t if det(*sorted(t),i))
        q = det(*sorted(t),witness)*det(*sorted(t),apex)
        assert q<0 if t==rim else q>0
    for v in small-support:
        N = set().union(*(t for t in tri if v in t))-{v}
        assert len(N)==5
        assert all(sum({v,w}<=f for f in old)==2 for w in N)
        assert all(det(apex,v,a,b)!=0 for a,b in combinations(N,2))
    half = rim|{apex,24,25}
    host,hh,hb = mesh(half,row["host"])
    assert len(host)==3 and host[1]==rim|{apex} and rim in hh
    assert all(det(*sorted(rim),i)*det(*sorted(rim),j)<0
               for i in small-rim for j in large-small)
    initial = [t|{apex} for t in tri if t!=rim]
    _,_,bd = mesh(small|{apex},initial,False)
    assert set(tri)-{rim}<=bd
    path,hull,surface = mesh(large,row["path"])
    assert len(path)==44 and old|hh == hull|{rim}
    assert sum(len(f)==4 for f in hull)==1
    assert all(sum(set(e)<=f for f in hull)==2 for e in combinations(rim,2))
    assert surface==(hb|set(tri))-{rim}
    assert path[0]==host[0] and path[-1]==host[-1]
    assert path[0]&path[1]=={3,10,apex} and path[-1]&path[-2]=={6,10,apex}
    j = row["order"].index(8)+1
    region = tri[7]|tri[8]|{apex}
    assert len(region)==5
    new = path[j:j+3]
    assert all(t<=region and {4,5}<=t for t in new)
    assert sum(map(volume,new))==sum(volume(tri[i]|{apex}) for i in [7,8])
    assert path[1:j]+path[j+3:-1] == [tri[i]|{apex} for i in row["order"] if i!=8]
    # Negative controls. Reject an invalid contact in the host and a
    # repeated tetrahedron, independently of the listed cone order.
    for bad in ([row["host"][0]]*3, row["host"][1:]+row["host"][:1]):
        try:
            mesh(half,bad)
        except AssertionError:
            continue
        raise AssertionError("bad host accepted")
    return len(pts),len(path),len(hull)


def graph_checks(row):
    line = (Path(__file__).resolve().parents[1]/"ladders"/"catalogue.txt")
    key,n,*values = map(int,line.read_text().splitlines()[0].split())
    assert (key,n)==(18,42) and len(values)==3*n
    g = [values[i:i+3] for i in range(0,len(values),3)]
    faces, side = [], {}
    for a in range(n):
        assert len(set(g[a]))==3
        for b in g[a]:
            if (a,b) not in side:
                i,j = a,b
                while (i,j) not in side:
                    side[i,j]=len(faces)
                    i,j = j,g[j][(g[j].index(i)+1)%3]
                assert (i,j)==(a,b)
                faces.append((a,b))
    assert len(faces)==23
    T = [[side[i,j] for j in g[i]] for i in range(n)]
    left = {(a,b):i for i,(x,y,z) in enumerate(T) for a,b in [(x,y),(y,z),(z,x)]}
    assert len(left)==3*n and all((b,a) in left for a,b in left)
    adj = [{b for a,b in left if a==i} for i in range(23)]
    assert all(len(adj[a]&adj[b])==2 for a,b in left)
    assert all(set(g[i])=={j for j in range(n) if len(set(T[i])&set(T[j]))==2}
               for i in range(n))

    # A Hamiltonian cycle of this cubic graph would leave a perfect matching.
    def enumerate_complements(unpaired,partner):
        if not unpaired:
            reached = {0}
            todo = [0]
            for a in todo:
                for b in g[a]:
                    if b!=partner[a] and b not in reached:
                        reached.add(b)
                        todo.append(b)
            assert len(reached)<n
            return 1
        i = min(unpaired,key=lambda j:(len(unpaired&set(g[j])),j))
        return sum(enumerate_complements(unpaired-{i,j},partner|{i:j,j:i})
                   for j in unpaired&set(g[i]))

    assert enumerate_complements(set(range(n)),{})==757
    root, target = row["root"],row["target"]
    assert T[root]==[3,6,10] and T[target]==[18,20,21]
    order = [root]+row["order"]
    assert sorted(order)==[i for i in range(n) if i!=7]
    assert all(j in g[i] for i,j in zip(order,order[1:]+[root]))
    used = set()
    mid = order.index(target)
    for arc in [order[:mid+1],[root]+order[mid:][::-1]]:
        used.update(zip(arc,arc[1:]))
    # Use the realized flow as reference. Extremality means zero reduced
    # distance at the target, witnessed by the slit and the target sides.
    flow = {(a,b):int((i,left[b,a]) in used)-int((left[b,a],i) in used)
            for (a,b),i in left.items()}
    for i,(a,b,c) in enumerate(T):
        assert flow[a,b]+flow[b,c]+flow[c,a]==2*((i==root)-(i==target))
    assert flow[3,6]==0 and flow[18,20]==0
    slit = row["slit"]
    assert slit==[3,1,8,18]
    assert all(flow[a,b]==1 for a,b in zip(slit,slit[1:]))
    distance = [100]*23
    distance[3] = 0
    for _ in range(23):
        for (a,b),w in flow.items():
            distance[b]=min(distance[b],distance[a]+int({a,b}!={3,6})-w)
    assert min(distance)>=0 and max(distance)<100
    assert all(distance[x]==0 for x in T[target]+T[root])
    S = set(T[target])
    q = T[target].copy()
    for b in q:
        for a in adj[b]-S:
            if flow[a,b]+distance[b]-distance[a]==1:
                S.add(a)
                q.append(a)
    S.update(T[root])
    assert all(distance[x]==0 for x in S)
    free = set(range(23))-S
    assert row["loose"]==[[0,2],[15,11,16,19]]
    assert sorted(free)==sorted(sum(row["loose"],[]))
    assert {frozenset((a,b)) for a,b in left if a in free and b in free}=={
        frozenset((a,b)) for l in row["loose"] for a,b in zip(l,l[1:])}
    return T,S


if __name__ == "__main__":
    row = loads((Path(__file__).parent/"example.json").read_text())
    print("vertices, path cells, facets", inspect(row))
    print("757 complements disconnected, slit and two loose paths verified")
    try:
        graph_checks(dict(row, slit=[3,8,18]))
    except AssertionError:
        print("invalid slit and two invalid host lists rejected")
    else:
        raise AssertionError("bad slit accepted")
