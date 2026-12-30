"""Deterministic checks beyond the exhaustive boundary enumeration."""
from itertools import combinations, product
import json
from pathlib import Path
from regions import Layout, edge, incidences, sides
from ladders import Ladder, check_ladders
from family import example
from small import small
from short import example as shorten
from stars import run_stars
from dark import check as check_dark
from triples import triples
from pentagons import example as pentagon_example


def pivots():
    data = json.loads(Path(__file__).with_name('pivots.json').read_text())
    assert set(data) == {''.join(q) for q in product('UW','UV','WV')}
    extra = json.loads(Path(__file__).with_name('centers.json').read_text())
    assert set(extra).isdisjoint(data) and len(extra)>=10
    turns = 0
    for target, (singleton,X,Y,pairs) in (data|extra).items():
        base = Layout(X,Y,pairs)
        assert pairs and singleton in base.root
        disks = {i:Ladder(base.faces[i],[base.n+j]) for j,i in enumerate(base.patches)}
        triangles = [t for j,t in enumerate(base.faces) if j not in base.patches]
        triangles += [t for strip in disks.values() for t in strip.tri.values()]
        T = incidences(triangles)
        links = [set() for i in range(base.n+len(pairs))]
        for a,b in T:
            links[a].add(b)
            links[b].add(a)
        assert all(len(links[a] & links[b]) == 2 for a,b in T)
        for s in base.root:
            c,k,seq,force=base.solve(s)
            if s==singleton:
                assert k == target
            routes={}
            for j,q in disks.items():
                req=[(a,b) for i,a,b in seq if i==j]
                paths,missed=q.routes(req,force.get(j))
                for z,path in zip(req,paths):
                    routes[(j,)+z]=path
            order=[]
            for i,a,b in seq:
                order.extend(routes[i,a,b] if i in disks else [base.faces[i]])
            assert all(len(set(a)&set(b))==2 for a,b in zip(order,order[1:]+order[:1]))
            assert len({tuple(sorted(t)) for t in order})==len(order)
            assert all(t in order for t in X)
            assert set(order[0]) & set(order[1]) & set(order[-1])=={s}
            turns+=1
    print('pivot and center turns checked', turns)


def protected():
    """High-degree middle sites on opposite sides of a paired layout."""
    X=[(0,1,5),(1,2,5),(2,4,5),(2,3,4),(5,7,0),(5,6,7),(7,8,0)]
    Y=[(0,1,8),(1,2,8),(2,3,8),(3,7,8),(3,6,7),(3,4,6),(4,5,6)]
    base=Layout(X,Y,[(1,2),(3,4),(5,6)])
    assert len(base.protected)==2 and not base.short
    faces=[t for t in base.faces if len(t)==3]
    for number,j in enumerate(base.patches):
        faces.extend(Ladder(base.faces[j],[base.n+number]).tri.values())
    links=[set() for _ in range(base.n+len(base.patches))]
    for i,j in incidences(faces):
        links[i].add(j)
        links[j].add(i)
    assert all(len(links[i]&links[j])==2 for i,j in incidences(faces))
    for singleton in base.root:
        base.solve(singleton)
    print('protected middle sites',sorted(base.protected))


def chamber(d):
    """Two nested d-gons with one central site."""
    triangles=[]
    for i in range(d):
        j=(i+1)%d
        triangles.extend([(i,j,i+d), (j,i+d,j+d), (i+d,j+d,2*d)])
    inc=incidences(triangles)
    adj=[set() for _ in triangles]
    for ids in inc.values():
        if len(ids)==2:
            i,j=ids
            adj[i].add(j)
            adj[j].add(i)
    ports=[inc[edge(i,(i+1)%d)][0] for i in range(d)]
    assert ports==list(range(0,3*d,3))
    assert all(len(adj[i])==(2 if i in ports else 3) for i in range(len(adj)))

    def paths(start,target,avoid):
        todo=[[start]]
        while todo:
            order=todo.pop()
            if order[-1]==target:
                yield order
            else:
                todo.extend(order+[q] for q in adj[order[-1]]-set(order)-avoid)

    def good(seq,required):
        if required-set(seq):
            return False
        miss=set(range(len(adj)))-set(seq)
        return not any(adj[i]&miss for i in miss)

    total=0
    border={i+1 for i in ports}
    assert border=={i for i,t in enumerate(triangles) if len(set(t)&set(range(d)))==1}
    for i,j in combinations(ports,2):
        for q in set(ports)-{i,j}:
            if d==5:
                g,h=set(ports)-{i,j,q}
                if abs(g-h) in (3,12):
                    continue
            assert any(good(seq,border|{q}) for seq in paths(i,j,set()))
            total+=1
    for a,b,c,f in combinations(ports,4):
        for i,j,u,v in ((a,b,c,f),(a,f,b,c)):
            demands=[{x,(x+3)%12} for x in border] if d==4 else [set()]
            for required in demands:
                assert any(good(p+q,required) for p in paths(i,j,{u,v})
                           for q in paths(u,v,set(p)))
                total+=1
    print('nonladder sides',d,'requests checked',total)


if __name__=='__main__':
    import sys
    assert __debug__
    check_ladders()
    pivots()
    chamber(4)
    chamber(5)
    for m in [7,11,17]:
        shorten(m)
    shorten(11,True)
    protected()
    run_stars()
    for m,k in [(5,1),(6,3),(9,6),(12,9)]:
        example(m,k)
    for r in (1,2,4,7):
        pentagon_example(r)
    check_dark()
    if '--all' in sys.argv:
        small()
        triples()
