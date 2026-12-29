"""Pentagonal chambers separated by ears. Exact progressive cone exchanges."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from family import plus, minus, scale, det, integer, normal, dot, under
from family import chord_value, geometry, volume6
from regions import Layout, incidences, edge, sides
from stars import check_order


def layout(r):
    m=4*r+5
    n=2*m+2
    A,B,C=0,m+1,n-4
    X=[(A,B,C)]
    groups=[(2*i,2*i+1,2*i+2) for i in range(5,m-3,4)]
    assert len(groups)==r
    ears=set(range(7,m-4,4))

    def fan(chain,z):
        X.extend((a,b,z) for a,b in zip(chain,chain[1:]+chain[:1]) if z not in (a,b))
    fan([i for i in range(m+2) if i not in ears],2)
    X.extend((i-1,i,i+1) for i in sorted(ears))
    fan([0]+list(range(n-1,C-1,-1)),n-1)
    fan(list(range(C,m,-1)),n-m)
    Y=[(A,1,n-1),(B,m,n-m)]
    for i in range(1,m):
        Y.extend([(i,n-i,n-i-1),(i,i+1,n-i-1)])
    base=Layout(X,Y,groups)
    T=[t for t in base.faces if len(t)==3]
    strips={}
    for k,j in enumerate(base.patches):
        rim=base.faces[j]
        assert len(rim)==5
        strip=[(a,b,n+k) for a,b in zip(rim,rim[1:]+rim[:1])]
        strips[j]=strip
        T.extend(strip)
    I=incidences(T)
    N=[set() for i in range(n+r)]
    for a,b in I:
        N[a].add(b)
        N[b].add(a)
    assert len(T)==2*len(N)-4 and all(len(e)==2 for e in I.values())
    assert all(len(N[a]&N[b])==2 for a,b in I)
    assert all(len(N[i])==5 for i in range(n,n+r))
    return base,T,strips


def limit(base,strips,near=None):
    A,B,C=base.root
    pos={A:(F(0),F(0)),B:(F(1),F(0)),C:(F(0),F(1))}
    depths={}
    todo=[(A,B,C,1),(B,C,A,1),(C,A,B,1)]
    while todo:
        i,j,k,h=todo.pop()
        v=base.child.get(edge(i,j))
        if v is not None:
            pos[v]=scale(F(1,2),plus(pos[i],pos[j]))
            depths[v]=(h,k)
            todo.extend(((i,v,k,h+1),(v,j,k,h+1)))
    local=defaultdict(F)
    for j,cells in strips.items():
        a,b,c,d,e=base.faces[j]
        u,v=minus(pos[c],pos[a]),minus(pos[e],pos[b])
        t=det(minus(pos[b],pos[a]),v)/det(u,v)
        o=plus(pos[a],scale(t,u))
        z=cells[0][-1]
        if near:
            f,g=near[z]
            pos[z]=plus(scale(F(1,8),o),scale(F(7,16),plus(pos[f],pos[g])))
        else:
            pos[z]=plus(scale(F(1,2),o),scale(F(1,4),plus(pos[c],pos[e])))
        local[d]=F(1)
        local[z]=F(2)
        group=[a,b,c,d,e,z]
        while True:
            lifted=[integer(pos[i]+(local[i],)) for i in group]
            if under([tuple(group.index(v) for v in cell) for cell in cells],lifted):
                break
            local[z]*=2
            assert local[z]<2**1000
    pos=[pos[i] for i in range(len(pos))]
    X=set(incidences(base.X))
    rungs=[(pos[a],pos[b]) for a,b in base.inc if (a,b) not in X]
    g=[sum(chord_value(a,b,p) for a,b in rungs) for p in pos]
    g=[h-g[A]-(g[B]-g[A])*u-(g[C]-g[A])*v for h,(u,v) in zip(g,pos)]
    return pos,g,local,depths


def wheel(strip,requests):
    """Find the paths in a five-cycle and check for independent omissions."""
    pos={edge(a,b):i for i,(a,b,_) in enumerate(strip)}
    active=set().union(*map(set,requests))
    assert len(active)==2*len(requests)
    paths=[]
    for a,b in requests:
        i,j=pos[a],pos[b]
        options=[]
        for step in [-1,1]:
            path=[i]
            while path[-1]!=j:
                path.append((path[-1]+step)%5)
            if not (set(path[1:-1])&{pos[s] for s in active}):
                options.append(path)
        paths.append(max(options,key=len))
    used=[i for q in paths for i in q]
    assert len(used)==len(set(used))
    assert 4<=len(used)<=5
    return [[strip[i] for i in q] for q in paths]


def cycle_on(base,T,strips,corner):
    colors,_,trail,extra=base.solve(corner)
    assert not extra
    walks={}
    for j,strip in strips.items():
        req=[(a,b) for i,a,b in trail if i==j]
        for pair,path in zip(req,wheel(strip,req)):
            walks[(j,)+pair]=path
    cycle=[]
    for i,a,b in trail:
        cycle.extend(walks[i,a,b] if i in strips else [base.faces[i]])
    assert len(cycle)==len(set(cycle)) and set(base.X)<=set(cycle)<=set(T)
    assert set(cycle[0])&set(cycle[1])&set(cycle[-1])=={corner}
    return cycle


def add_all(T,Z,cycle,protected,replacement=None):
    """Find an order of additions for the concrete tests, using the current owners."""
    P=len(Z)-1
    order=[(P,)+t for t in cycle[1:]]
    left=set(T)-set(cycle)
    old=set(order)
    if replacement is not None:
        i,new,*restored=replacement
        order[i:i+1]=new
        for t in restored:
            left.remove(t)
    against_replacement=0
    def attempt():
        for t in sorted(left):
            for a,b in sorted(sides(t)-protected):
                side={P,a,b}
                owners=[i for i,q in enumerate(order) if side<=set(q)]
                if not owners:
                    continue
                i,=owners
                x,=set(order[i])-side
                y,=set(t)-{a,b}
                g=normal(Z[P],Z[x],Z[y])
                if dot(g,Z[a])*dot(g,Z[b])>=0:
                    continue
                h=normal(Z[P],Z[a],Z[b])
                assert dot(h,Z[x])*dot(h,Z[y])<0
                now=[(P,x,y,a),(P,x,y,b),(x,y,a,b)]
                assert all(volume6(q,Z)>0 for q in now)
                assert (sum(volume6(q,Z) for q in now)==
                        volume6(order[i],Z)+volume6((P,)+t,Z))
                start=(set(order[i-1]) if i else {P,*T[0]})&set(order[i])
                finish=(set(order[i+1]) if i+1<len(order) else {P,*T[0]})&set(order[i])
                assert len(start)==len(finish)==3
                patch=next(q for q in permutations(now)
                           if start<=set(q[0]) and finish<=set(q[2]))
                return t,i,patch
        raise AssertionError('no available addition')
    while left:
        t,i,patch=attempt()
        left.remove(t)
        against_replacement+=int(order[i] not in old)
        order[i:i+1]=patch
    check_order(T,Z,cycle,order,all_rim=False)
    return len(order),against_replacement


def example(r):
    base,T,strips=layout(r)
    Z,free,blocked,_,_=geometry(base,{},T,limit(base,strips))
    assert blocked==set(range(len(base.X)))
    records=[]
    for c in base.root:
        cycle=cycle_on(base,T,strips,c)
        records.append(add_all(T,Z,cycle,set(incidences(base.X))))
    print('pentagons',r,'sites',len(Z)-1,'cells and later owners',records,flush=True)

if __name__=='__main__':
    assert __debug__
    for r in (1,2,4,7):
        example(r)
