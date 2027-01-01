"""Replay the exact two figures, all width-count inequalities and a delayed contact."""
from itertools import product
from math import gcd
from collections import Counter
from audit_uniform_stairs import cells,region,exact,need,actual
from stair_reader import H,V,append,boundary,labeling,difference,tile,Boundary,domain

def eqword(m,directions):
    g=()
    for d,x in directions:g=append(g,d,x,m)
    return g


def initial():
    a,b=3,4
    T=[(l+3*j,y,3,4) for l,y in [(0,0),(0,4),(8,8),(4,12),(4,16)] for j in range(4)]
    F=region(T)
    actual(F,a,b,T)
    need(domain(F))
    B=Boundary(F,a,b,(b-1,0))
    need(not B.flip)
    u,d=(8,20),(0,0)
    stair=B.stair(u,1,d,0)
    need(stair==((4,12,2),(8,8,1),(0,0,2)),stair)
    g=difference(B.fa[3,0],B.fa[8,20],3)
    p=[(V,8),(H,8),(V,4),(H,2),(V,8),(H,-5)]
    need(g==eqword(3,p))
    actual(F,a,b,tile(F,a,b))
    print('Opening',len(T),'tiles, sections',stair,'word',g)


def crossing():
    T=[(-4,-4,3,4),(-4,0,3,4),(-1,0,3,4),(2,-1,4,3),(2,2,4,3)]
    F=region(T)
    actual(F,3,4,T)
    need(domain(F))
    bd=boundary(F)
    need((1,0) in bd[0,0] and (-1,0) in bd[0,0] and (6,3) in bd)
    origin=(-4,-4)
    for m in [4,3]:
        g=labeling(bd,m,origin)
        need(g[0,0]==eqword(m,[(H,3),(V,4),(H,1)]))
        if m==4:need(g[0,0]==())
        path=eqword(m,[(H,6),(V,3)])
        route=eqword(m,[(H,2),(V,-1),(H,4),(V,4)])
        need(difference(g[0,0],g[6,3],m)==route)
        need((path==route)==(m==4))
        print('Cut example G',m,'start',g[0,0],'path',path,'skeleton',route)
    # The four bottom and four top cells abut along the very same tile's interior.
    need(all((x,y) in cells(T[3]) for x in range(2,6) for y in (-1,0)))
    actual(F,3,4,tile(F,3,4))


def lengths():
    count=Counter()
    for b in range(3,24):
        for a in range(2,b):
            if gcd(a,b)!=1:continue
            totals={(u*b+v*a,u,v) for u in range(a) for v in range(b)
                    if u*b+v*a<a*b}
            good={(k*b)%a:k for k in range(1,a)}
            for j in range(1,b):
                for k in range(1,a):
                    for x in [k*b+a,-k*b+(b-1)*a,k*b]:
                        D=abs(x-j*a)
                        need(0<D<a*b and D%a!=0 and D<=good[D%a]*b)
                        if x==k*b:count['low endpoint tests']+=1
                        else:count['section transitions']+=1
            for D in range(1,a*b):
                if not (D%a and D<=good[D%a]*b):continue
                K=good[D%a]
                for E,u,v in totals:
                    if E<=D and E%a==D%a:
                        need(E==D==K*b and u==K and v==0)
                        count['allowed complete sums']+=1
                count['length budgets']+=1
    print('Length identities',dict(count))


def excluded():
    # Negative controls supplied by a separate reviewer. The upper interruption has
    # offset 3 or 6 from the proposed internal seam x=0, not a prescribed low grid
    # endpoint of a level-C horizontal coset with the chosen alignment.
    base=[(-5,-4,4,3),(-1,-4,4,3),(-4,-1,4,3),(0,-1,3,4),
          (3,-4,3,4),(6,-4,3,4),(8,0,3,4)]
    for extra in ([],[(3,0,3,4)]):
        T=base+extra
        F=region(T)
        actual(F,3,4,T)
        need(domain(F))
        start=(0,-4)
        end=(8,0)
        lab=labeling(boundary(F),3,start)
        want=eqword(3,[(V,4),(H,8)])
        need(lab[end]==want)
        first=next(i for i in range(3,8) if (i,0) not in F)
        need(first in (3,6))
        print('Excluded delay example, actual interruption',first,'group match',want)


if __name__=='__main__':
    initial()
    crossing()
    lengths()
    excluded()
    print('PASS')
