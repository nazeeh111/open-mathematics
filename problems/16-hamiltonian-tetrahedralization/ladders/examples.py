"""Construct and check exact marked hulls based on the first 42-node seed."""
import argparse
import json
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path
from verify import Sphere

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

HERE = Path(__file__).resolve().parent


def base():
    row = list(map(int,(HERE/'catalogue.txt').read_text().splitlines()[0].split()))
    s = Sphere(row)
    assert s.key==(42,18) and 7 in s.g[2]
    return s


def circuits(g,omit):
    """All spanning 2-factors of a cubic graph with the specified vertices deleted."""
    kept = set(range(len(g)))-set(omit)
    available = {i:set(g[i])&kept for i in kept}
    if any(len(t)<2 for t in available.values()):
        return
    def run(todo):
        if not todo:
            cycles=[]
            left=kept.copy()
            while left:
                first=min(left)
                seq=[]
                v=first
                while v in left:
                    seq.append(v)
                    left.remove(v)
                    if len(seq)==1:
                        v=min(available[v])
                    else:
                        v,=available[v]-{seq[-2]}
                assert v==first
                cycles.append(seq)
            yield cycles
            return
        a=min(todo,key=lambda i: (len(available[i]&todo),i))
        for b in sorted(available[a]&todo):
            available[a].remove(b)
            available[b].remove(a)
            yield from run(todo-{a,b})
            available[a].add(b)
            available[b].add(a)
    yield from run({i for i in kept if len(available[i])==3})


def odd_lengths(s):
    total=two=0
    separated=set()
    for cs in circuits(s.g,[]):
        total+=1
        assert len(cs)>1
        if len(cs)==2:
            two+=1
            left=set(cs[0])
            separated.update(e for e in s.edges if (e[0] in left)!=(e[1] in left))
    assert (total,two)==(757,422)
    assert (2,7) not in separated and len(s.edges)-len(separated)==10
    print("two cycles",two,"of",total,"edges never separated",len(s.edges)-len(separated))


def coordinates(tri,rim,flat):
    """Solve a weighted barycentric drawing, then integrate its face planes."""
    n=len(set().union(*tri))
    points={k:tuple(map(Fraction,v)) for k,v in zip(rim,[(0,0),(1,0),(0,1)])}
    interior=sorted(set(range(n))-set(rim))
    edges=sorted({tuple(e) for t in tri for e in combinations(sorted(t),2)})
    adj=[{} for _ in range(n)]
    for k,(a,b) in enumerate(edges):
        w=0 if {a,b}==flat else 1+(k*7+3)%13
        adj[a][b]=adj[b][a]=w
    M=[]
    for i in interior:
        coeff=[sum(adj[i].values()) if i==j else -adj[i].get(j,0) for j in interior]
        M.append(list(map(Fraction,coeff+[
            sum(adj[i].get(j,0)*points[j][k] for j in rim) for k in (0,1)])))
    for i in range(len(M)):
        assert M[i][i]>0
        M[i]=[v/M[i][i] for v in M[i]]
        for j in range(len(M)):
            if i!=j and M[j][i]:
                M[j]=[a-M[j][i]*b for a,b in zip(M[j],M[i])]
    points.update({i:tuple(t[-2:]) for i,t in zip(interior,M)})
    # Clear the two-dimensional denominators before computing determinants.
    from math import lcm
    D=lcm(*(v.denominator for row in points.values() for v in row))
    xy=[tuple(int(D*v) for v in points[i]) for i in range(n)]
    def turn(i,j,k):
        (x,y),(a,b),(u,v)=xy[i],xy[j],xy[k]
        return (a-x)*(v-y)-(b-y)*(u-x)
    left={}
    for f,t in enumerate(tri):
        a,b,c=sorted(t)
        assert turn(a,b,c)!=0
        z=[a,b,c] if turn(a,b,c)>0 else [b,a,c]
        for i,j in zip(z,z[1:]+z[:1]):
            assert (i,j) not in left
            left[i,j]=f
    planes={0:[0]*n}
    todo=[0]
    for f in todo:
        for (a,b),u in left.items():
            if u==f and (b,a) in left:
                v=left[b,a]
                row=[x-adj[a][b]*turn(a,b,j) for j,x in enumerate(planes[f])]
                if v not in planes:
                    todo.append(v)
                    planes[v]=row
                assert planes[v]==row
    assert len(todo)==len(tri)
    height=[1+max(t[j] for t in planes.values()) for j in range(n)]
    return [(x,y,1,h) for (x,y),h in zip(xy,height)]+[(0,0,0,1)]


def det(points,a,b,c,d):
    # Signed homogeneous determinant, with positive last coordinates.
    x=points[a]
    y,z,w=[[p*x[3]-q*points[v][3] for p,q in zip(points[v][:3],x[:3])] for v in (b,c,d)]
    vol=sum(y[i]*(z[i-2]*w[i-1]-z[i-1]*w[i-2]) for i in range(3))
    assert vol%(x[3]**2)==0
    return vol//(x[3]**2)


def expand(s,k,which,flat_pair):
    assert k>=2
    a,b=sorted(s.tri[2]&s.tri[7])
    start=len(s.faces)
    path=[a]+list(range(start,start+k-1))+[b]
    triangles=list(s.tri)
    for f in (2,7):
        top,=s.tri[f]-{a,b}
        block=[frozenset((top,x,y)) for x,y in zip(path,path[1:])]
        triangles[f]=block[0]
        triangles.extend(block[1:])
    root=0 if which<0 else (2 if which==0 else s.n+which-1)
    rim=sorted(triangles[root])
    flat=set.intersection(*(set(s.tri[f]) for f in flat_pair)) if flat_pair else set()
    assert not (set(flat_pair)&{root,2,7})
    pts=coordinates(triangles[:root]+triangles[root+1:],rim,flat)
    return triangles,root,pts


def mesh(tri,root,points):
    g=[sorted(j for j,t in enumerate(tri) if len(f&t)==2) for f in tri]
    assert all(len(x)==3 for x in g)
    p=len(points)-1
    ball=[t|{p} for t in tri]
    records={}
    for hole in [None]+[v for v in range(len(g)) if v!=root]:
        pair=None
        if hole is not None:
            for i in g[hole]:
                if i==root:
                    continue
                common=ball[hole]&ball[i]
                x,=ball[hole]-common
                y,=ball[i]-common
                a,b,c=sorted(common)
                vals=[det(points,x,y,u,v) for u,v in [(a,b),(b,c),(c,a)]]
                if min(vals)>0 or max(vals)<0:
                    pair=(i,[(common-{k})|{x,y} for k in sorted(common)])
                    break
            if not pair:
                continue
        for group in circuits(g,[] if hole is None else [hole]):
            if len(group)!=1:
                continue
            cyc,=group
            pos=cyc.index(root)
            row=cyc[pos+1:]+cyc[:pos]
            u,v=sorted((row[0],row[-1]))
            if (u,v) in records:
                continue
            if row[0]!=u:
                row.reverse()
            a=ball[u]&ball[root]
            b=ball[v]&ball[root]
            cells=[ball[t] for t in row]
            if pair:
                i,repl=pair
                j=row.index(i)
                start=cells[j]&cells[j-1] if j else a
                end=cells[j]&cells[j+1] if j+1<len(cells) else b
                new=sorted(repl,key=lambda t:int(end<=t)-int(start<=t))
                assert start<=new[0] and end<=new[-1]
                cells[j:j+1]=new
            records[u,v]=dict(first=sorted(a),last=sorted(b),cells=[sorted(t) for t in cells],
                              omitted=hole)
            if len(records)==3:
                return [records[k] for k in sorted(records)]
    raise AssertionError(("more repairs needed",root,len(records)))


def verify(points,tri,root,flat_pair,records):
    """Check the original convex hull and a complete ordered mesh for each pair."""
    p=len(points)-1
    V=set(range(p+1))
    assert all(len(r)==4 and r[3]>0 and all(type(x) is int for x in r) for r in points)
    boundary=(set(tri)-{tri[root]})|{frozenset([a,b,p]) for a,b in combinations(tri[root],2)}
    assert set().union(*boundary)==V and len(boundary)==2*len(V)-4
    @lru_cache(None)
    def side(t,v):
        return det(points,*sorted(t),v)
    # Check the section before adjoining p, including strict visibility.
    F=tri[root]
    assert all(side(F,v)*side(F,p)<0 for v in V-F-{p})
    assert all(side(t,p)!=0 for t in tri if t!=F)
    facets=defaultdict(list)
    for t in boundary:
        vals=[side(t,i) for i in range(p+1)]
        assert min(vals)<0==max(vals) or min(vals)==0<max(vals)
        facets[frozenset(i for i,z in enumerate(vals) if not z)].append(t)
    assert len(facets)==len(boundary)-bool(flat_pair)
    # Every vertex is incident to a strictly supporting triangle.
    assert set().union(*(f for f in facets if len(f)==3))==V
    for h,parts in facets.items():
        assert len(parts)==len(h)-2
        if len(parts)>1:
            assert set(parts)=={tri[i] for i in flat_pair} and len(h)==4
            a,b=parts
            i,j=sorted(a&b)
            k,=a-b
            l,=b-a
            assert det(points,i,j,k,p)*det(points,i,j,l,p)<0
            assert det(points,k,l,i,p)*det(points,k,l,j,p)<0
    # A closed triangulated sphere of supporting pieces has no missing facets.
    edges=defaultdict(int)
    for t in boundary:
        for e in combinations(sorted(t),2):
            edges[e]+=1
    assert set(edges.values())=={2}
    def vol(t):
        a,b,c,d=sorted(t)
        denominator=points[a][3]*points[b][3]*points[c][3]*points[d][3]
        return Fraction(abs(det(points,a,b,c,d)),denominator)
    total=sum(vol(t|{p}) for t in boundary if p not in t)
    @lru_cache(None)
    def signset(t):
        values=[side(t,k) for k in range(p+1)]
        return ({k for k,x in enumerate(values) if x>0},
                {k for k,x in enumerate(values) if x<0})
    @lru_cache(None)
    def clean(A,B):
        # Combine weak separating forms, all oriented in the same sense.
        # Their sum must separate strictly away from the shared vertices.
        common=A&B
        extra=(A|B)-common
        for q in combinations(sorted(extra),3-len(common)):
            pos,neg=signset(common.union(q))
            if (A.isdisjoint(pos) and B.isdisjoint(neg) or
                B.isdisjoint(pos) and A.isdisjoint(neg)):
                extra=extra-pos-neg
                if not extra:
                    return True
        return False
    ends=set()
    for q in records:
        a,b=frozenset(q["first"]),frozenset(q["last"])
        ends.add(frozenset([a,b]))
        cells=list(map(frozenset,q["cells"]))
        assert len(set(cells))==len(cells) and all(len(t)==4 and t<=V and vol(t)>0 for t in cells)
        assert all(clean(s,t) for s,t in combinations(cells,2))
        assert a<=cells[0] and b<=cells[-1]
        assert all(len(t&u)==3 for t,u in zip(cells,cells[1:]))
        links=defaultdict(list)
        for t in cells:
            for i in t:
                links[t-{i}].append(side(t-{i},i))
        assert {f for f,h in links.items() if len(h)==1}==boundary
        assert all(len(h)==1 or len(h)==2 and h[0]*h[1]<0 for h in links.values())
        assert sum(map(vol,cells))==total
    assert ends=={frozenset(pair) for pair in combinations([f for f in boundary if p in f],2)}


def run():
    parser=argparse.ArgumentParser()
    parser.add_argument('--emit',action='store_true')
    args=parser.parse_args()
    s=base()
    odd_lengths(s)
    for k,r,flat in [(2,0,()),(3,1,()),(5,-1,(21,29)),(7,-1,())]:
        tri,i,points=expand(s,k,r,flat)
        out=mesh(tri,i,points)
        verify(points,tri,i,flat,out)
        row=dict(k=k,root=i,flat=list(flat),triangles=list(map(sorted,tri)),
                 homogeneous=points,paths=out)
        path=HERE/('strip%d.json'%k)
        body=json.dumps(row,separators=(',',':'))+'\n'
        if args.emit:
            path.write_text(body)
        else:
            assert path.read_text()==body
        print(path.name,len(points),i,[len(t["cells"]) for t in out],[t["omitted"] for t in out],flush=True)


if __name__=='__main__':
    run()
