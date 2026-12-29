"""Two successive exchanges from a missed rung and further additions at their owners."""
from pentagons import Layout, incidences, limit, wheel, add_all
from family import geometry, normal, dot, volume6


def sample(near=False):
    # Opening 0,15,26. The perimeter is labeled 0 through 29 in cyclic order.
    X=[(0,15,26), (0,11,15), (0,1,11), (1,2,11), (2,3,11), (3,4,11),
       (4,6,11), (4,5,6), (6,7,11), (7,9,11), (7,8,9), (9,10,11),
       (11,12,15), (12,14,15), (12,13,14), (28,27,29), (27,26,29),
       (26,0,29), (26,25,15), (25,24,15), (24,16,15), (24,20,16),
       (24,22,20), (24,23,22), (22,21,20), (20,18,16), (20,19,18), (18,17,16)]
    Y=[(0,1,29),(15,14,16)]
    for i in range(1,14):
        Y.extend([(i,30-i,29-i),(i,i+1,29-i)])
    base=Layout(X,Y,[(10,11,12),(14,15,16)])
    T=[t for t in base.faces if len(t)==3]
    strips={}
    for k,j in enumerate(base.patches):
        rim=base.faces[j]
        strip=[(a,b,30+k) for a,b in zip(rim,rim[1:]+rim[:1])]
        strips[j]=strip
        T.extend(strip)
    N=[set() for _ in range(32)]
    for a,b in incidences(T):
        N[a].add(b)
        N[b].add(a)
    assert all(len(N[a]&N[b])==2 for a,b in incidences(T))
    colors,_=base.color(26)
    assert colors[6]==colors[7]==colors[23]
    assert not base.hosts(colors, released={(6,23),(7,23)})
    trail=base.contour(colors)
    walks={}
    for j,strip in strips.items():
        req=[(a,b) for i,a,b in trail if i==j]
        for pair,path in zip(req,wheel(strip,req)):
            walks[(j,)+pair]=path
    cycle=[]
    for i,a,b in trail:
        cycle.extend(walks[i,a,b] if i in strips else [base.faces[i]])
    assert set(cycle[0])&set(cycle[1])&set(cycle[-1])=={26}
    shift={30:(6,23),31:(7,23)} if near else None
    Z,free,blocked,_,_=geometry(base,{},T,limit(base,strips,shift))
    assert blocked==set(range(len(X)))
    left=set(T)-set(cycle)
    assert {(6,23,30),(6,7,23),(23,7,31)}<=left
    assert {(6,23),(7,23)}<=free
    for i,j in [(6,30),(23,30),(23,31),(7,31)]:
        assert ((i,j) in free)==(not near)
    return Z,T,cycle,set(incidences(X))


def crossing(Z,i,j,v,w):
    P=len(Z)-1
    g=normal(Z[P],Z[i],Z[j])
    f=normal(Z[P],Z[v],Z[w])
    assert dot(g,Z[v])*dot(g,Z[w])<0
    assert dot(f,Z[i])*dot(f,Z[j])<0


def repair(Z,T,cycle,protected,a,b,x):
    P=len(Z)-1
    U,=[t for t in T if set(t)=={a,b,x}]
    V=(6,7,23)
    z,=set(V)-{a,b}
    H,=[t for t in cycle if {a,x}<=set(t)]
    w,=set(H)-{a,x}
    crossing(Z,a,b,x,z)
    R,S,D=(P,a,x,z),(P,b,x,z),(a,b,x,z)
    assert all(volume6(q,Z)>0 for q in (R,S,D))
    assert sum(volume6(q,Z) for q in (R,S,D))==sum(volume6((P,)+t,Z) for t in (U,V))
    crossing(Z,a,x,w,z)
    first,middle,last=(P,a,w,z),(a,x,w,z),(P,x,w,z)
    assert all(volume6(q,Z)>0 for q in (first,middle,last))
    assert sum(volume6(q,Z) for q in (first,middle,last))==volume6((P,)+H,Z)+volume6(R,Z)
    new=[first,middle,D,S,last]
    i=cycle.index(H)
    before,after=(P,)+cycle[i-1],(P,)+cycle[(i+1)%len(cycle)]
    if len(set(before)&set(new[0]))!=3:
        new.reverse()
    assert len(set(before)&set(new[0]))==len(set(after)&set(new[-1]))==3
    assert all(len(set(c)&set(d))==3 for c,d in zip(new,new[1:]))
    return add_all(T,Z,cycle,protected,replacement=(i-1,new,U,V))


def single(Z,T,cycle,protected,a,b,x):
    """Exchange a missed port directly at one free spoke and continue."""
    P=len(Z)-1
    U,=[t for t in T if set(t)=={a,b,x}]
    H,=[t for t in cycle if {a,x}<=set(t)]
    w,=set(H)-{a,x}
    crossing(Z,a,x,w,b)
    new=[(P,a,w,b),(a,x,w,b),(P,x,w,b)]
    assert all(volume6(q,Z)>0 for q in new)
    assert sum(volume6(q,Z) for q in new)==volume6((P,)+H,Z)+volume6((P,)+U,Z)
    i=cycle.index(H)
    if len(({P}|set(cycle[i-1]))&set(new[0]))!=3:
        new.reverse()
    return add_all(T,Z,cycle,protected,replacement=(i-1,new,U))


def check():
    first=sample()
    second=sample(near=True)
    options=[(6,23,30),(23,6,30),(23,7,31),(7,23,31)]
    for name,data,op,starts in [('single',first,single,options),
                               ('double',first,repair,options),
                               ('blocked spokes',second,repair,[options[0],options[-1]])]:
        results=[op(*data,*q) for q in starts]
        assert all(cells==66 and later>0 for cells,later in results)
        print('dark sector',name,'cells and later owners',results)


if __name__=='__main__':
    assert __debug__
    check()
