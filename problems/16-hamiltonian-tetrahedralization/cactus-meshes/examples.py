"""Exact cactus meshes, including branching, flat corners and bridge insertions."""
from cactus import (key, difference, determinant, attach, Chamber, extract,
                    solve, outside, pairs, walk, nodes)
from audit import Audit
from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm
from itertools import product


def point(q):
    return tuple(q)+(1,)


def initial():
    P={i:point(q) for i,q in enumerate([
        (0,0,-2),(0,0,2),(2,0,0),(0,2,0),(-2,-2,0)])}
    cells=[key(0,1,i,j) for i,j in pairs((2,3,4,2))]
    return P,cells


def square():
    P={i:point(q) for i,q in enumerate([
        (0,0,-3),(0,0,3),(2,0,0),(0,2,0),(-2,0,0),(0,-2,0)])}
    cells=[key(0,1,i,j) for i,j in pairs((2,3,4,5,2))]
    return P,cells


def newpoint(P,cells,visible,tie=False):
    """Place beyond a single triangle or a pair, optionally reaching a support."""
    vis=set(visible)
    mid=set.intersection(*map(set,vis))
    diff=set().union(*map(set,vis))-mid
    if not diff:
        target=next(t for t in cells if mid<=set(t))
        diff=set(target)-mid
    u=[sum(P[i][j] for i in mid) for j in range(4)]
    v=[sum(P[i][j] for i in diff) for j in range(4)]
    shell=outside(cells)
    assert vis<=shell
    ratios=[F(v[3],u[3])]
    for f in shell-vis:
        D=lambda w:determinant(*(P[i] for i in f),w)
        assert D(u)!=0
        ratios.append(F(D(v),D(u)))
    top=max(ratios)
    scale=top if tie else F(int(top)+2)
    a,b=scale.numerator,scale.denominator
    raw=[a*x-b*y for x,y in zip(u,v)]
    den=gcd(*raw)
    pt=tuple(z//den for z in raw)
    assert pt[3]>0
    found=set()
    equal=set()
    for f in shell:
        inside=next(difference(f,t) for t in cells if set(f)<=set(t))
        D=lambda w:determinant(*(P[i] for i in f),w)
        val=D(P[inside])*D(pt)
        if val<0:
            found.add(f)
        if val==0:
            equal.add(f)
    assert found==vis and bool(equal)==tie
    label=max(P)+1
    P[label]=pt
    return label


def grow(P,cells,p,q,x,y,length=3,tie=False):
    """Attach a new ring at the terminal cell pqxy by strict pair insertions."""
    assert length>=3
    chain=[p]
    for t in range(length-2):
        a=chain[-1]
        vis=[key(x,y,p),key(x,y,q)] if not t else [key(x,a,q),key(y,a,q)]
        z=newpoint(P,cells,vis,tie and t==length-3)
        if t:
            cells.remove(key(x,y,a,q))
        cells.extend([key(x,y,a,z),key(x,y,z,q)])
        chain.append(z)
    return chain+[q]


def tree(layers,order=4,flat=False):
    assert order in (3,4)
    P,T=square()
    chain=[(0,1,i,j) for i,j in pairs([2,3,4,5])]
    for level in range(layers):
        future=[]
        for k,(p,q,x,y) in enumerate(chain):
            C=grow(P,T,p,q,x,y,order,flat and level==layers-1 and k==len(chain)-1)
            for i,j in [C[:2],C[-2:]]:
                future.append((x,y,i,j))
        chain=future
    return P,T


def flat_corner():
    P,T=initial()
    P[5]=point((0,-2,2))
    T.remove(key(0,1,4,2))
    T.extend([key(0,1,4,5),key(0,1,5,2)])
    return P,T


def marked_rings(P,T):
    """Open at every strict terminal pair in each direction."""
    parts,edges,I=extract(T)
    assert len(I)==1
    key0,=I
    observer=Audit(P)
    observer.mesh(T)
    events=Counter()
    Q=Chamber(P,I[key0],events)
    tests=0
    for edge,sites in Q.R.items():
        p,q=edge
        for a,b in pairs(sites+sites[:1]):
            if key(a,b) in Q.R:
                continue
            f,g=key(p,a,b),key(q,a,b)
            if frozenset(f) not in observer.facets or frozenset(g) not in observer.facets:
                continue
            for x,y in [(a,b),(b,a)]:
                K=Q.whole(p,q,Q.orient(edge,x,y))
                assert len(K)<=2*len(P)-8
                observer.mesh(K,path=True)
                tests+=1
    return tests,observer.pairs,events


def attach_wings(P,T,face,tip,sides):
    arm=[]
    for side in sides:
        base=key(tip,*side)
        v=newpoint(P,T,[base])
        arm.append(key(v,*base))
        T.append(arm[-1])
    return [arm[0],key(*face,tip),arm[1]]


def attachments():
    """One strict crossing of each type, then a flat switch of two cyclic sides."""
    total=Counter()
    q=0
    for flat in (False,True):
        for wanted in ([(0,2),(0,3)],[(0,2),(2,3)]):
            if flat and (2,3) in wanted:
                continue
            P,T=initial()
            F0=key(0,2,3)
            if flat:
                # On plane of the other terminal triangle, beyond F0 alone.
                P[5]=point((2,2,-2))
            else:
                newpoint(P,T,[F0])
            D=key(*F0,5)
            T.append(D)
            H=attach_wings(P,T,F0,5,wanted)
            requested=solve(P,T,start=D)
            original=Audit(P)
            original.mesh(T)
            _,_,I=extract(T)
            R,=I.values()
            result=attach(P,H,False,F0,Chamber(P,R,total),total)
            original.mesh(result,path=True)
            original.mesh(requested[0],path=True)
            main,cycle,events=solve(P,T)
            assert cycle
            original.mesh(main,cycle=True)
            q+=original.pairs
            print("Junction","flat" if flat else "strict",wanted,len(result),"cells",flush=True)
    for flag in ("boundary cone","strict junction","flat junction"):
        assert total[flag]
    return q,total


def other_cases():
    e=Counter()
    checked=0
    # A two-cell square pyramid forces the flat diagonal exchange.
    P={i:point(v) for i,v in enumerate([
        (0,0,0),(2,0,0),(2,2,0),(0,2,0),(1,1,3)])}
    T=[key(0,1,2,4),key(0,2,3,4)]
    D=Audit(P)
    D.mesh(T)
    K,closed,ev=solve(P,T)
    assert not closed and set(T).isdisjoint(K)
    D.mesh(K,path=True)
    checked+=D.pairs
    e.update(ev)
    # Unbounded construction sampled one level farther, once per hull.
    for tie in (False,True):
        P,T=tree(3,4,tie)
        D=Audit(P)
        D.mesh(T)
        K,closed,ev=solve(P,T)
        assert closed
        D.mesh(K,cycle=True)
        e.update(ev)
        checked+=D.pairs
        print("large",len(P),"vertices",len(T),"old",len(K),"new",
              "minimum degree",min(D.deg.values()),"polygons",
              sorted(len(f) for f in D.facets if len(f)>3),flush=True)
    return checked,e


def run():
    whole=pairs_checked=0
    totals=Counter()
    sources=[("flat corner",flat_corner()),("single",initial()),
             ("fork",tree(2)),("deeper",tree(3,3)),("flat join",tree(2,4,True))]
    for name,(P,T) in sources:
        q=Audit(P)
        q.mesh(T)
        route,cyc,op=solve(P,T)
        assert cyc
        q.mesh(route,cycle=True)
        totals.update(op)
        pts,checked,more=marked_rings(P,T)
        totals.update(more)
        whole+=pts
        pairs_checked+=checked+q.pairs
        print(name,len(P),"vertices",len(T),"old",len(route),"new",
              pts,"opening tests","minimum degree",min(q.deg.values()),
              "polygons",sorted(len(f) for f in q.facets if len(f)>3),flush=True)
    q,more=attachments()
    totals.update(more)
    pairs_checked+=q
    q,more=other_cases()
    totals.update(more)
    pairs_checked+=q
    print("Total opening tests",whole,"distinct pairs checked per mesh, summed",pairs_checked)
    print("Operations",dict(totals))
    assert all(totals[c] for c in ('first return','second return','bare return',
                                   'flat corner','flat insertion','strict insertion'))


if __name__=="__main__":
    run()
