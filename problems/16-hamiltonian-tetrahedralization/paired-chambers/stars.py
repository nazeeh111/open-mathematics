"""Rim protection, degree-four tests and exact replacements in bipyramids."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from family import integer, normal, dot, volume6, plus, minus, scale
from regions import sides, incidences


def inspect(T, Z, flat=None):
    """Check all supports, the location of the last point P and the three-cycles."""
    P = len(Z)-1
    E = incidences(T)
    assert len(T) == 2*P-4 and all(len(L)==2 for L in E.values())
    N = [set() for _ in range(P)]
    for i,j in E:
        N[i].add(j)
        N[j].add(i)
    assert all(len(N[i]&N[j])==2 for i,j in E)
    assert all(len(S)>=4 for S in N)
    for i,t in enumerate(T):
        s = normal(*(Z[j] for j in t))
        others = [(j,dot(s,v)) for j,v in enumerate(Z) if j not in t]
        on = {j for j,v in others if not v}
        assert on==(flat-set(t) if flat and flat.issuperset(t) else set())
        values = [v for j,v in others if v]
        assert all(v*values[0]>0 for v in values[:-1])
        assert (values[-1]*values[0] < 0) == (i==0) and values[-1]
    free = set()
    for e,(i,j) in E.items():
        if 0 in (i,j):
            continue
        u, = set(T[i])-set(e)
        v, = set(T[j])-set(e)
        s = normal(Z[P], Z[u], Z[v])
        a,b = e
        if dot(s,Z[a])*dot(s,Z[b])<0:
            free.add(e)
    return N,free


def closure(T,N,free):
    """Repeatedly reserve the possible opposite triangles in selected stars."""
    E = incidences(T)
    adj = [set() for t in T]
    hosts = [set() for t in T]
    for e,(i,j) in E.items():
        adj[i].add(j)
        adj[j].add(i)
        if e in free:
            hosts[i].add(j)
            hosts[j].add(i)
    low = {i for i,r in enumerate(N) if len(r)==4}-set(T[0])
    outer = {i for i,t in enumerate(T) if set(t)&set(T[0])}
    inner = set(range(len(T)))-outer
    stars = {x:{i for i,t in enumerate(T) if x in t} for x in low}
    residual = {i for i in inner if not low.intersection(T[i])}
    initial = {i for i in inner if not hosts[i]}
    all_stars = set().union(*stars.values())
    elementary = all(hosts[i]-all_stars for i in residual)
    reserve = set()
    marked = set()
    while True:
        new = {i for i in inner-marked if hosts[i] <= reserve}
        if not new:
            break
        for i in new:
            for x in low.intersection(T[i]):
                center, = stars[x]-adj[i]-{i}
                reserve.add(center)
        marked.update(new)
    return elementary, not (marked&residual), initial, marked, residual


def check_order(T,Z,cycle,order,flat_change=None,all_rim=True):
    P = len(Z)-1
    assert cycle[0]==T[0] and len(cycle)==len(set(cycle))
    assert all(len(set(a)&set(b))==2 for a,b in zip(cycle,cycle[1:]+cycle[:1]))
    if all_rim:
        assert all(not set(t)&set(T[0]) for t in set(T)-set(cycle))
    assert all(volume6(s,Z)>0 for s in order)
    assert all(len(set(a)&set(b))==3 for a,b in zip(order,order[1:]))
    assert {P}|(set(T[0])&set(cycle[1]))<=set(order[0])
    assert {P}|(set(T[0])&set(cycle[-1]))<=set(order[-1])
    faces=defaultdict(list)
    for s in order:
        for f in combinations(sorted(s),3):
            other, = set(s)-set(f)
            faces[f].append(other)
    exterior={tuple(sorted((P,)+e)) for e in sides(T[0])}|{tuple(sorted(t)) for t in T[1:]}
    if flat_change:
        old,new=flat_change
        exterior.difference_update(tuple(sorted(f)) for f in old)
        exterior.update(tuple(sorted(f)) for f in new)
    assert {f for f,owners in faces.items() if len(owners)==1}==exterior
    for f,owners in faces.items():
        assert len(owners)<=2
        if len(owners)==2:
            g=normal(*(Z[i] for i in f))
            assert dot(g,Z[owners[0]])*dot(g,Z[owners[1]])<0
    assert sum(volume6(s,Z) for s in order)==sum(volume6((P,)+t,Z) for t in T[1:])


def star_fill(P, x, Z, free, star, first, last, alignment, flat_edge):
    assert len(star)==4 and all(x in t for t in star)
    boundary = set().union(*map(set,star))-{x}
    left, right = set(first)-{x}, set(last)-{x}
    assert not left&right and left|right == boundary
    if alignment is not None:
        a,b=alignment
        assert not dot(normal(Z[P],Z[x],Z[a]),Z[b])
        cells=[(pole,a,b,w) for pole in [P,x] for w in boundary-{a,b}]
    else:
        e=flat_edge or next(e for e in sorted(free) if x in e and set(e)-{x}<=boundary)
        assert e in free
        u,v=[t for t in star if set(e)<=set(t)]
        c,=set(u)-set(e)
        d,=set(v)-set(e)
        a,b=e
        cells=[(P,)+t for t in star if t not in (u,v)]
        cells.extend([(P,c,d,a),(P,c,d,b)])
        assert (volume6((a,b,c,d),Z)==0)==bool(flat_edge)
        if not flat_edge:
            cells.append((a,b,c,d))
    def valid(chain):
        return (left|{P}<=set(chain[0]) and right|{P}<=set(chain[-1]) and
                all(len(set(s)&set(t))==3 for s,t in zip(chain,chain[1:])))
    return next(chain for chain in permutations(cells) if valid(chain))


def bipyramid(count,flat=False):
    m=5*count
    z=[(F(i),F(i*i),F(0)) for i in range(m)]
    mid=scale(F(1,2),plus(z[0],z[1]))
    cen=scale(F(1,2),plus(z[3],mid))
    A,B,P=m,m+1,m+2
    top,bottom=plus(cen,(0,0,1)),minus(cen,(0,0,1))
    f=scale(F(1,3),plus(top,plus(z[0],z[1])))
    p=plus(f,scale(F(1,128),minus(mid,cen)))
    if flat:
        z[8]=(F(8),F(64),F(-4,159))
    Z=list(map(integer,z+[top,bottom,p]))
    def at(r,i):
        return (r, i%m, (i+1)%m)
    T=[at(r,i) for r in (A,B) for i in range(m)]
    N,free=inspect(T,Z,{A,7,8,9} if flat else None)
    assert closure(T,N,free)[:2]==(True,True)
    missed=set(range(3,m,5))
    cycle=[]
    # The last missed column is m-2. At column 0 we enter in the bottom row.
    row=B
    for i in range(m):
        cycle.append(at(row,i))
        if i in missed:
            assert row==A
        else:
            row=A+B-row
            cycle.append(at(row,i))
    assert row==B
    cycle=cycle[cycle.index(T[0]):]+cycle[:cycle.index(T[0])]
    assert set(T)-set(cycle)=={at(B,i) for i in missed}
    changes={}
    for x in missed:
        star={t for t in T if x in t}
        pos=[j for j,t in enumerate(cycle) if x in t]
        j=pos[0]
        assert pos==[j,j+1,j+2] and j>0
        align=(A,B) if x==3 else None
        base_edge=(8,A) if flat and x==8 else None
        changes[j]=star_fill(P,x,Z,free,star,cycle[j],cycle[j+2],align,base_edge)
    j,order=1,[]
    while j<len(cycle):
        if j in changes:
            order.extend(changes[j])
            j+=3
        else:
            order.append((P,)+cycle[j])
            j+=1
    swap=([at(A,7),at(A,8)],[(A,7,9),(7,8,9)]) if flat else None
    check_order(T,Z,cycle,order,swap)
    assert len(order)==2*m+count-2-int(flat)
    print('bipyramid',m,'aligned',1,'strict',count-1-int(flat),
          'flat',int(flat),'cells',len(order))


def overlap():
    """Two touching squares in a ladder. The original order omits one node in each."""
    for i in range(2,26):
        G={(r,j):{(r,j-1),(r,j+1),(1-r,j)} for r in (0,1) for j in range(i+3)}
        for r in (0,1):
            a,w,z,b=(r,i-1),(r,i),(1-r,i),(1-r,i+1)
            u,v=(1-r,i-1),(r,i+1)
            old=[a,w,z,b]
            new=[a,u,z,w,v,b]
            for path in (old,new):
                assert len(path)==len(set(path)) and all(y in G[x] for x,y in zip(path,path[1:]))
            assert set(new)==set(old)|{u,v}
            assert w in G[a]&G[z] and z in G[w]&G[b]
    print('overlap routes checked',48)


def indirect():
    """The iterative test applies but testing all off-rim stars at once fails."""
    coords=[(41,-36,84), (90,11,43), (3,41,-91), (-83,31,47), (-83,-49,28),
            (-71,70,-4), (92,29,26), (-16,-95,25), (-11,-3,-99), (79,41,-45),
            (-84,38,39), (73,65,-20), (29,54,79), (-18,12,98), (3,-15,-99)]
    Z=[q+(1,) for q in coords]
    T=[]
    for t in combinations(range(len(Z)),3):
        plane=normal(*(Z[i] for i in t))
        values=[dot(plane,p) for i,p in enumerate(Z) if i not in t]
        if all(v*values[0]>0 for v in values):
            T.append(t)
    T.remove((2,5,8))
    T.insert(0,(2,5,8))
    Z.append((-7900079,10800108,-19400194,300000))
    N,free=inspect(T,Z)
    easy,accepted,start,end,residual=closure(T,N,free)
    assert not easy and accepted and start=={12} and end=={12,14}
    assert residual=={7,18,19,25}
    print('iterated test',len(coords),'sites, selected',sorted(end))


def run_stars():
    indirect()
    overlap()
    for n in (2,3,8):
        bipyramid(n)
    bipyramid(3,flat=True)

if __name__=='__main__':
    assert __debug__
    run_stars()
