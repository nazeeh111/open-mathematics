"""Small exhaustive comparisons using the seven-site and octahedral examples."""
from itertools import combinations
from collections import defaultdict
from functools import lru_cache
from layers import (det,plane,check_boundary,check_mesh,faces,edges,face_owners,
                    layer_order,middle_arcs,opposite)
from chain import orders

example=[(6,0,2,1),(4,5,-3,1),(-2,8,5,1),(-3,1,2,1),
         (-7,-3,-2,1),(-2,-7,-2,1),(2,-2,1,1)]
octahedron=[(1,0,0,1),(0,-1,0,1),(0,0,1,1),(-1,0,0,1),(0,1,0,1),(0,0,-1,1)]


def signotope(P,C):
    for W in combinations(C,5):
        signs=[det(P,W[:j]+W[j+1:]) for j in range(5)]
        assert all(signs)
        if sum(x*y<0 for x,y in zip(signs,signs[1:]))>1:
            return False
    return True


def hull(P):
    F={}
    for f in combinations(range(len(P)),3):
        signs=[det(P,f+(v,)) for v in range(len(P)) if v not in f]
        if min(signs)>0 or max(signs)<0:
            F[f]=min(signs)>0
    check_boundary(P,set(F))
    return F


def enumerate_meshes(P,F):
    """Attach one positive tetrahedron at a time to an unfilled oriented face."""
    triangles=defaultdict(list)
    boundary={}
    for t in combinations(range(len(P)),4):
        if not det(P,t):
            continue
        boundary[t]=[(f,det(P,f+(opposite(t,f),))>0) for f in faces(t)]
        for item in boundary[t]:
            triangles[item].append(t)

    def attach(want,used,present):
        if not want:
            check_mesh(P,sorted(used),set(F),False)
            yield used
            return
        item=min(want.items())
        for t in triangles[item]:
            if t in used or any(f in present or want.get(f,b)!=b for f,b in boundary[t]):
                continue
            pending=want.copy()
            full=present.copy()
            for f,b in boundary[t]:
                if f in pending:
                    del pending[f]
                    full.add(f)
                else:
                    pending[f]=not b
            yield from attach(pending,used|{t},full)
    return set(attach(F,frozenset(),set()))


def neighbors(meshes):
    # A two-cell and a three-cell filling of one five-set differ by
    # exactly all five four-subsets on it.
    adj={M:set() for M in meshes}
    for M,N in combinations(meshes,2):
        diff=M^N
        if len(diff)==5 and len(set().union(*diff))==5:
            assert {len(M-N),len(N-M)}=={2,3}
            adj[M].add(N)
            adj[N].add(M)
    todo=set(adj)
    parts=[]
    while todo:
        q=[todo.pop()]
        for M in q:
            q.extend(adj[M]&todo)
            todo-=adj[M]
        parts.append(len(q))
    return sorted(parts)


def chronology(M,C,order):
    rank={t:i for i,t in enumerate(order)}
    after=defaultdict(set)
    before=defaultdict(set)
    own=face_owners(M)
    rim=set()
    for f,pair in own.items():
        if len(pair)==2:
            a,b=sorted(pair,key=rank.get)
            after[a].add(b);before[b].add(a)
        else:
            rim.update(edges(f))
    transitive=set()
    reach={}
    for t in reversed(order):
        s=set().union(*(reach[u] for u in after[t]))
        transitive.update((t,u) for u in after[t]&s)
        reach[t]=s|after[t]
    pos={v:i for i,v in enumerate(C)}
    links=defaultdict(set)
    for t in M:
        for e in edges(t):
            if e not in rim:
                links[e].update(set(t)-set(e))
    predicted=set()
    for e,lk in links.items():
        i,j=sorted(map(pos.get,e))
        sides=[{v for v in lk if i<pos[v]<j}]
        sides.append(lk-sides[0])
        assert all(sides)
        for side in sides:
            if len(side)==1:
                v,=side
                f=tuple(sorted(e+(v,)))
                predicted.add(tuple(sorted(own[f],key=rank.get)))
    assert predicted==transitive
    direct=all(v in after[u] for u,v in zip(order,order[1:]))
    test=(len(links)==len(predicted) and sum(not after[t] for t in M)==1
          and sum(not before[t] for t in M)==1)
    assert direct==test
    return direct


def polygon_paths(P,C,first):
    """Enumerate the positive polygon paths, stopping at each sink."""
    X=frozenset(first['bottom'])
    Y=frozenset(first['top'])
    pos={v:i for i,v in enumerate(C)}

    @lru_cache(None)
    def paths(state):
        adj=defaultdict(set)
        for f in state:
            for e in edges(f):
                adj[e].add(f)
        out=[]
        for pair in adj.values():
            if len(pair)==1:
                continue
            f,g=pair
            t=tuple(sorted(set(f)|set(g)))
            if det(P,tuple(sorted(f,key=pos.get))+(opposite(t,f),))>=0:
                continue
            assert det(P,tuple(sorted(g,key=pos.get))+(opposite(t,g),))<0
            new=state^set(faces(t))
            for tail in paths(new):
                out.append((t,)+tail)
        if not out:
            assert state==Y
            return [()]
        return out
    all_paths=paths(X)
    return paths.cache_info().currsize,all_paths


def run(P):
    F=hull(P)
    meshes=enumerate_meshes(P,F)
    parts=neighbors(meshes)
    cycles=list(orders(set(F)))
    main=tuple(range(len(P)))
    assert main in cycles
    universal=0
    along_main=0
    for C in cycles:
        compatible=0
        for M in meshes:
            misses=middle_arcs(M,F,C)
            order=layer_order(P,sorted(M),C)
            assert bool(order)==(not misses)
            if order:
                compatible+=1
                direct=chronology(M,C,order['flips'])
                if C==main:
                    along_main+=int(direct)
        universal+=int(compatible==len(meshes))
        if P==example:
            assert signotope(P,C)==(compatible==len(meshes))
        if C==main:
            assert compatible==len(meshes)
    print('sites',len(P),'cells in meshes',sorted(map(len,meshes)))
    print('components',parts,'equators',len(cycles),'universal',universal,
          'chronological meshes along displayed order',along_main)
    if P==octahedron:
        assert parts==[1,1,1] and along_main==0
    else:
        assert parts==[len(meshes)]
        n,paths=polygon_paths(P,main,layer_order(P,sorted(next(iter(meshes))),main))
        assert n==42 and {frozenset(path) for path in paths}==meshes
        print('polygon triangulations',n,'positive paths',len(paths))


if __name__=='__main__':
    forms=[(0,1,2),(0,2,6),(0,5,6),(2,3,4),(3,4,5)]
    rows=[plane(*(example[i] for i in f)) for f in forms]
    coeff=[36,10,952,651,714]
    assert all(sum(x*y for x,y in zip(col,coeff))==0 for col in zip(*rows))
    print('positive dependence verified')
    run(example)
    run(octahedron)
