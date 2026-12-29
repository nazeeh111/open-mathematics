"""Rational realizations, dual contours and the marked tetrahedralizations."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations
from math import ceil, lcm
from regions import Layout, edge, incidences, sides
from ladders import Ladder


def structure(m,k):
    """m-1 quadrangular chambers, each with k fully blocked interior triangles."""
    assert m >= 5 and k >= 1
    n = 2*m+2
    a,b,c = 0,m+1,n-3
    X = [(a,b,c)]
    Y = [(a,1,n-1),(b,m,n-m)]
    pairs = []
    def fan(chain, center):
        X.extend((center,i,j) for i,j in zip(chain,chain[1:]+chain[:1])
                 if center not in (i,j))
    fan(list(range(b+1)),2)
    fan([a]+list(range(n-1,c-1,-1)),n-1)
    fan(list(range(c,b-1,-1)),n-m)
    for i in range(1,m):
        pairs.append((len(Y),len(Y)+1))
        Y += [(i,i+1,n-i-1),(i,n-i-1,n-i)]
    base = Layout(X,Y,pairs)
    extra = n
    strips = {}
    for j in base.patches:
        strips[j] = Ladder(base.faces[j],range(extra,extra+k+1))
        extra += k+1
    all_tri = [f for j,f in enumerate(base.faces) if j not in strips]
    all_tri += [t for strip in strips.values() for t in strip.tri.values()]
    assert len(all_tri) == 2*extra-4
    T = incidences(all_tri)
    assert all(len(q)==2 for q in T.values())
    link = [set() for i in range(extra)]
    for u,v in T:
        link[u].add(v)
        link[v].add(u)
    assert all(len(link[u]&link[v])==2 for u,v in T)
    assert all(len(link[v])==4 for v in range(n,extra))
    return base,strips,all_tri


def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))


def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))


def scale(s,v):
    return tuple(s*x for x in v)


def det(a,b):
    return a[0]*b[1]-a[1]*b[0]


def area(a,b,c):
    return det(minus(b,a),minus(c,a))


def integer(point):
    d=lcm(*(c.denominator for c in point))
    return tuple(int(d*c) for c in point)+(d,)


def normal(a,b,c):
    def minor(i,j,k):
        return ((a[i]*b[j]-a[j]*b[i])*c[k]
                +(a[j]*b[k]-a[k]*b[j])*c[i]
                +(a[k]*b[i]-a[i]*b[k])*c[j])
    return (-minor(1,2,3),minor(0,2,3),-minor(0,1,3),minor(0,1,2))


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def under(faces, pts):
    for t in faces:
        s = normal(*(pts[i] for i in t))
        if s[2] == 0 or any(dot(s,p)*s[2] >= 0
                             for i,p in enumerate(pts) if i not in t):
            return False
    return True


def chord_value(a,b,p):
    return min(F(0),area(a,b,p))


def limit(base, strips):
    """Map a sheared parabolic ridge to each chamber by a planar projectivity."""
    A,B,C = base.root
    pos={A:(F(0),F(0)),B:(F(1),F(0)),C:(F(0),F(1))}
    depths={}
    todo=[(A,B,C,1),(B,C,A,1),(C,A,B,1)]
    while todo:
        a,b,c,h = todo.pop()
        v = base.child.get(edge(a,b))
        if v is None:
            continue
        pos[v]=scale(F(1,2),plus(pos[a],pos[b]))
        depths[v]=(h,c)
        todo.extend(((a,v,c,h+1),(v,b,c,h+1)))
    local=defaultdict(F)
    for ch in strips.values():
        a,c,b,d=(pos[i] for i in ch.corners)
        den=det(minus(b,a),minus(d,c))
        r=det(minus(c,a),minus(d,c))/den
        s=det(minus(c,a),minus(b,a))/den
        assert 0<r<1 and 0<s<1
        o=plus(a,scale(r,minus(b,a)))+(F(1),)
        assert o==plus(c,scale(s,minus(d,c)))+(F(1),)
        X=minus(scale(2*r,b+(F(1),)),o)
        Y=minus(scale(2*s,d+(F(1),)),o)
        for j,i in enumerate(ch.inner,1):
            y=F(j,ch.length)
            h=1-y*y
            x=-h/4
            u,v,z=plus(o,plus(scale(x,X),scale(y,Y)))
            assert z>0
            pos[i]=(u/z,v/z)
            local[i]=h/z
    pos=[pos[i] for i in range(len(pos))]
    chords=[(pos[a],pos[b]) for a,b in base.inc if edge(a,b) not in base.rim
            and any(j in base.patches for j in base.inc[a,b])]
    g=[sum(chord_value(a,b,p) for a,b in chords) for p in pos]
    g=[h-g[A]-(g[B]-g[A])*u-(g[C]-g[A])*v for h,(u,v) in zip(g,pos)]
    assert all(h>=0 for h in g)
    return pos, g, local, depths


def free_sides(faces, p):
    free=set()
    for e, which in incidences(faces).items():
        if len(which)==1:
            continue
        j,k=which
        u,=set(faces[j])-set(e)
        v,=set(faces[k])-set(e)
        a,b=e
        d=area(p[u],p[v],p[a])*area(p[u],p[v],p[b])
        if d==0:
            return None
        if d<0:
            free.add(e)
    return free


def geometry(base, strips, T, data=None):
    pos, crease, local, depths=limit(base,strips) if data is None else data
    A,B,C=base.root
    ht=max(d for d,_ in depths.values())
    bits=4
    while True:
        h=[(2**bits)*w+local[i] for i,w in enumerate(crease)]
        pts=[integer(p+(z,)) for p,z in zip(pos,h)]
        if under(T[len(base.X):],pts):
            break
        bits*=2
        assert bits<=4096
    assert all(h[i]>0 for i in range(len(h)) if i not in base.root)
    nbits=4
    wanted=set(range(len(base.X)))
    for idx,t in enumerate(T):
        for strip in strips.values():
            if t[0]==strip.corners[0] and set(t[1:])<=set(strip.inner):
                wanted.add(idx)
    assert len(wanted)==len(base.X)+sum(ch.length-2 for ch in strips.values())
    while True:
        q=pos[:]
        for i,(depth,c) in depths.items():
            f=F(1,2**(nbits*(ht+1-depth)))
            q[i]=plus(scale(1-f,pos[i]),scale(f,pos[c]))
        pts=[integer(p+(z,)) for p,z in zip(q,h)]
        if under(T[1:],pts):
            free=free_sides(T[1:],q)
            if free is not None and {i for i,t in enumerate(T) if not (sides(t)&free)}==wanted:
                break
        nbits*=2
        assert nbits<=4096
    # Homogeneous spatial vertices, followed by the stacking point.
    M=1+ceil(max(h))
    Z=[(M*x,M*y,M*z,M*d-z) for x,y,z,d in pts] + [(0,0,-M,1)]
    p=len(pts)
    for i,t in enumerate(T):
        g=normal(*(Z[j] for j in t))
        vals=[dot(g,v) for k,v in enumerate(Z) if k not in t]
        assert all(x*vals[0]>0 for x in vals[:-1])
        assert (vals[-1]*vals[0]<0)==(i==0)
    return Z,free,wanted,bits,nbits


def lift(base,strips,T,singleton):
    colors,case,seq,force=base.solve(singleton)
    paths={}
    holes=set()
    for j,L in strips.items():
        asks=[(a,b) for i,a,b in seq if i==j]
        answers,missed=L.routes(asks,force.get(j))
        for pair,path in zip(asks,answers):
            paths[(j,)+pair]=path
        holes.update(missed)
    cycle=[]
    for i,a,b in seq:
        cycle.extend(paths[i,a,b] if i in strips else [base.faces[i]])
    assert set(T)==set(cycle)|holes and len(cycle)==len(set(cycle))
    assert all(len(set(a)&set(b))==2 for a,b in zip(cycle,cycle[1:]+cycle[:1]))
    assert (set(cycle[1])&set(cycle[0])&set(cycle[-1]))=={singleton}
    return cycle,holes


def volume6(t,Z):
    a,b,c,d=(Z[i] for i in t)
    return abs(F(dot(normal(a,b,c),d),a[3]*b[3]*c[3]*d[3]))


def exchanges(T,Z,free,protected,cycle,holes):
    P=len(Z)-1
    assert set(T[i] for i in protected)<=set(cycle)
    assert cycle[0]==T[0]
    patch={}
    for h in holes:
        choices=[g for g in cycle[1:] if len(set(g)&set(h))==2
                 and tuple(sorted(set(g)&set(h))) in free]
        assert choices and all(g not in patch for g in choices)
        patch[choices[0]]=h
    order=[]
    used=set()
    for j,t in enumerate(cycle[1:],1):
        if t not in patch:
            order.append((P,)+tuple(t))
            continue
        h=patch[t]
        common=set(t)&set(h)
        x,=set(t)-common
        y,=set(h)-common
        a,=common&set(cycle[j-1])
        b,=common-{a}
        assert b in cycle[(j+1)%len(cycle)]
        assert not (used&{t,h})
        used.update((t,h))
        order.extend([(P,x,y,a),(x,y,a,b),(P,x,y,b)])
    assert len(order)==len(T)-1+len(holes)
    for t in order:
        assert volume6(t,Z)>0
    assert all(len(set(a)&set(b))==3 for a,b in zip(order,order[1:]))
    assert set(cycle[0])&set(cycle[1])<=set(order[0]) and P in order[0]
    assert set(cycle[0])&set(cycle[-1])<=set(order[-1]) and P in order[-1]
    by_face=defaultdict(list)
    for t in order:
        for f in combinations(sorted(t),3):
            u,=set(t)-set(f)
            by_face[f].append(u)
    rim={tuple(sorted((P,)+e)) for e in sides(T[0])}
    assert {f for f,v in by_face.items() if len(v)==1}==rim|{tuple(sorted(t)) for t in T[1:]}
    for f,v in by_face.items():
        assert len(v)<=2
        if len(v)==2:
            g=normal(*(Z[i] for i in f))
            assert dot(g,Z[v[0]])*dot(g,Z[v[1]])<0
    assert sum(volume6(t,Z) for t in order)==sum(volume6((P,)+t,Z) for t in T[1:])
    return order


def example(m,k):
    base,strips,T=structure(m,k)
    Z,free,protected,power,depth=geometry(base,strips,T)
    lengths=[]
    for singleton in base.root:
        cycle,holes=lift(base,strips,T,singleton)
        order=exchanges(T,Z,free,protected,cycle,holes)
        lengths.append((len(cycle),len(order)))
    print(m,k,'sites',len(Z)-1,'blocked',len(protected),'powers',power,depth,
          'cycle and cell counts',lengths,flush=True)


if __name__=='__main__':
    assert __debug__
    for j,k in [(5,1),(6,3),(9,6),(12,9)]:
        example(j,k)
