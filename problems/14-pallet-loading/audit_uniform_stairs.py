"""Falsification suite using a separate exact-cover recursion and independent coset distance."""
from collections import Counter
from itertools import combinations,chain,product
from random import Random
import stair_reader as sr

stats=Counter()
rng=Random(209101)


def need(z,detail='check failed'):
    if not z:raise ArithmeticError(detail)


def cells(r):
    x,y,w,h=r
    return frozenset((x+i,y+j) for j in range(h) for i in range(w))


def region(T):return set().union(*(cells(t) for t in T))


def exact(F,a,b):
    if not F:
        yield ()
        return
    x,y=min(F,key=lambda p:(p[1],p[0]))
    for w,h in [(a,b),(b,a)]:
        t=(x,y,w,h)
        S=cells(t)
        if S<=F:
            for r in exact(F-S,a,b):yield (t,)+r


def actual(F,a,b,T):
    need(len(T)*a*b==len(F) and region(T)==F)
    need(all({w,h}=={a,b} for x,y,w,h in T))


def add(g,d,v,b):
    L=list(g)
    if len(L)>0 and L[-1][0]==d:
        v+=L.pop()[1]
    y=v%b
    return tuple(L+[(d,y)]) if y else tuple(L)


def distance(g,d,b):
    # Relative coset distance from a remote horizontal coset, 2+len(g)
    # letters farther along the chosen ray than any needed vertex.
    R=4+2*len(g)
    w=list((1-k%2,b-1) for k in range(R))
    for D,x in g:
        if w and w[-1][0]==D:x+=w.pop()[1]
        if x%b:w.append((D,x%b))
    if w[-1][0]==d:w.pop()
    return len(w)+1-R


def score(T,b,source):
    # Compute all labels by direct clockwise perimeters from each shared vertex.
    available=set(T)
    labels={source:()}
    while available:
        progress=False
        for r in list(available):
            x,y,w,h=r
            walk=([(x+i,y) for i in range(w)]+[(x+w,y+j) for j in range(h)]+
                  [(x+w-i,y+h) for i in range(w)]+[(x,y+h-j) for j in range(h)])
            p=next((i for i,z in enumerate(walk) if z in labels),None)
            if p is None:continue
            walk=walk[p:]+walk[:p+1]
            for u,v in zip(walk,walk[1:]):
                d=int(u[0]==v[0])
                z=add(labels[u],d,v[d]-u[d],b)
                need(labels.setdefault(v,z)==z)
            available.remove(r)
            progress=True
        need(progress)
    values=[]
    for x,y,w,h in T:
        g=labels[x,y]
        d=int(w==b)
        h0=distance(g,d,b)
        need(h0==sr.level(g,d))
        values.append(h0)
    m=max(min(distance(g,d,b) for d in (0,1)) for g in labels.values())
    return sum(values),m


def audit(F,a,b,deep=True):
    if not sr.domain(F):return
    Ts=list(exact(F,a,b))
    ans=sr.tile(F,a,b)
    need((ans is not None)==bool(Ts),(F,a,b,Ts,ans))
    if ans is not None:actual(F,a,b,ans)
    stats['test regions']+=1
    if not Ts:
        stats['untileable']+=1
        return
    stats['tileable']+=1
    stats['all tilings']+=len(Ts)
    stats['multiple tilings']+=int(len(Ts)>1)
    if not deep:return
    origin_candidates=sorted(sr.boundary(F))
    for o in {origin_candidates[0],rng.choice(origin_candidates)}:
        B=sr.Boundary(F,a,b,o)
        need(B.valid,(o,F))
        values=[score(T,b,o) for T in Ts]
        best=min(z for z,_ in values)
        mins=[T for T,(v,m) in zip(Ts,values) if v==best]
        for v,m in values:
            if v==best:need(m in (B.maximum,B.maximum+1))
        keys=set()
        for kind,s,boxes,path in B.choices(exhaust=True):
            keys.add(s)
            if kind=='stair':
                need(all(set(boxes)<=set(T) for T in mins),('false stair',o,F,kind,path,Ts))
                stats['minima containing forced block']+=len(mins)
            else:
                need(any(set(boxes)<=set(T) for T in mins),('unjustified R',o,F,s,Ts))
            stats[kind]+=1
            stats['transposed options']+=B.flip
        need(keys==(B.up or B.down))


def arbitrary():
    # All 6-cell subsets of a 4 by 4 box, and sampled 12-cell subsets.
    base=list(product(range(4),range(4)))
    for c in combinations(base,6):
        F=set(c)
        if len(next(sr.components(F)))==6:audit(F,2,3,False)
    for j in range(400):
        a,b=rng.choice([(2,3),(2,5),(3,4)])
        w,h=b+2,max(a,b-1)+3
        start=(rng.randrange(w),rng.randrange(h))
        F={start};adj=set()
        size=a*b*rng.choice([1,2])
        while len(F)<size:
            for x,y in F:
                for i,j in sr.DIRECTIONS:
                    if 0<=x+i<w and 0<=y+j<h:adj.add((x+i,y+j))
            adj-=F
            F.add(rng.choice(sorted(adj)))
        if len(F)%(a*b)==0:audit(F,a,b,False)
    p1=(0,0,2,3)
    p2=(2,3,3,2)
    F=region([p1,p2])
    actual(F,2,3,sr.tile(F,2,3))
    need(sr.tile({(0,0),(1,1),(1,2),(1,3),(1,4),(1,5)},2,3) is None)
    try:sr.tile(set(product(range(3),repeat=2))-{(1,1)},2,3)
    except ValueError:pass
    else:raise ArithmeticError('hole accepted')
    print('Point contacts and holes checked.',dict(stats),flush=True)


def random_shapes():
    for a,b in [(2,3),(2,5),(3,4),(3,5),(4,5),(5,7)]:
        for n in range(32):
            if n%8==0:F=region([(0,0,a*b,a*b)])
            else:F=region([(0,0,*rng.choice([(a,b),(b,a)]))])
            for _ in range(1+n%7):
                for _ in range(40):
                    x,y=rng.choice(sorted(F))
                    u,v=rng.choice(sr.DIRECTIONS)
                    w,h=rng.choice([(a,b),(b,a)])
                    x=x+1 if u==1 else x-w if u==-1 else x-rng.randrange(w)
                    y=y+1 if v==1 else y-h if v==-1 else y-rng.randrange(h)
                    P=cells((x,y,w,h))
                    if P.isdisjoint(F) and sr.domain(F|P):
                        F.update(P)
                        break
            audit(F,a,b,n<12)
        print('Random',a,b,dict(stats),flush=True)


def staircase(a,b,sections):
    x=y=0
    F=set()
    for shift,k in sections:
        need(abs(shift)<a and 1<=k<a)
        x+=shift*b
        F.update(cells((x,y,a*b,k*b)))
        y+=k*b
    return F


def staircases():
    for a,b in [(2,3),(2,5),(3,4),(4,5),(5,7),(7,8)]:
        cases=[[(0,1)],[(0,a-1)],[(0,1),(1,1),(-1,1)],
            [(0,1),(a-1,1),(a-1,a-1),(-(a-1),1),(-(a-1),1)],
            [(0,1)]+[(1 if j%2==0 else -1,1) for j in range(6)]]
        for sections in cases:
            F=staircase(a,b,sections)
            B=sr.Boundary(F,a,b,(b-1,0))
            need(not B.flip and B.valid)
            up=(sum(i*b for i,k in sections),sum(k*b for i,k in sections))
            dn=(0,0)
            need(up in B.up and dn in B.down)
            path=B.stair(up,0,dn,0)
            need(path is not None and len(path)==len(sections),(sections,path))
            need(sum(s[2] for s in path)==sum(k for i,k in sections))
            need(path[0][0]==sum(i*b for i,k in sections))
            stats['deep stairs']+=1
            if a<=3 and len(sections)<=3:audit(F,a,b)
        print('Stairs',a,b,'count',stats['deep stairs'],flush=True)


if __name__=='__main__':
    arbitrary()
    staircases()
    random_shapes()
    print('PASS',dict(stats))
