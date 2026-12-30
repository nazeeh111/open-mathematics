"""Physical and arithmetic checks of the five-grid corollary."""
from collections import Counter
from fractions import Fraction as Q
from math import gcd
from random import Random

import price_grids as grid

stats = Counter()
rng = Random(930623)


def check(a,b,K,L,literal=False):
    W,H = K*b,L*b
    A = a//gcd(a,b)
    assert min(K,L)>=A
    w,z = W%a,H%a
    D = min(w*z,(a-w)*(a-z))
    r,s = K%A,L%A
    target = Q(W*H-D,a*b)
    options = []
    if not w*z:
        options.append(0)
    else:
        if w+z<=a:
            options.append(min((r*b//a)*z,(s*b//a)*w))
        if w+z>=a:
            options.append(min(((A-r)*b//a)*(a-z),((A-s)*b//a)*(a-w)))
    best = min(options)
    if len(options)==2:
        stats['ties']+=1
        stats['tie improvements']+=int(options[0]>options[1])
    if not w*z:
        stats['full grids']+=1
    elif not best:
        stats['integral optimum by matching price']+=1
    elif best<b:
        stats['rounded optimum']+=1
    else:
        stats['gap retained']+=1
    flip = rng.randrange(2)
    p,q = (b,a) if rng.randrange(2) else (a,b)
    if flip:
        W,H = H,W
    n = int(target)
    plan = grid.bounds(W,H,p,q,n)
    assert grid.verify(W,H,p,q,n,plan)
    assert plan.upper==target and plan.sharp==(best<b)
    assert plan.count*a*b==W*H-D-a*best
    assert grid.decide(W,H,p,q,n)==(True if best<b else None)
    assert grid.decide(W,H,p,q,plan.count)
    assert grid.decide(W,H,p,q,n+1) is False
    assert 1<=len(plan.grids)<=5
    stats['symbolic cases']+=1
    stats['max count bits']=max(stats['max count bits'],n.bit_length())
    if not literal:
        j=0
        for g in plan.grids:
            assert plan.tile(j)==(g.x,g.y,g.width,g.height)
            assert plan.tile(j+g.count-1)==(g.right-g.width,g.top-g.height,g.width,g.height)
            j+=g.count
            stats['boundary lookups']+=2
        assert j==plan.count
        return
    cells=set()
    for i in range(plan.count):
        x,y,u,v=plan.tile(i)
        assert 0<=x<=W-u and 0<=y<=H-v and (u,v) in ((a,b),(b,a))
        for col in range(x,x+u):
            for row in range(y,y+v):
                assert (col,row) not in cells
                cells.add((col,row))
        stats['physical tiles']+=1
    assert W*H-len(cells)==D+a*best
    stats['literal layouts']+=1


def main():
    for case in ((5,7,7,7),(5,2,9,9),(5,2,6,6),(5,7,17,17),(3,5,4,4),
                 (7,3,8,10),(8,3,11,14),(13,2,23,25)):
        check(*case,True)
    for a in range(1,10):
        for b in range(1,10):
            A=a//gcd(a,b)
            for K in range(A,2*A):
                for L in range(A,2*A):
                    check(a,b,K,L,K*b<=24 and L*b<=24)
    for e in (11,257,1024,4096):
        k=1<<e
        for a,b in ((k+1,k+3),(k+3,k+1),(k//2,5),(7,2*k+1)):
            A=a//gcd(a,b)
            for K,L in ((A+1,A+1),(2*A-1,3*A-1),(k*A+1,k*A+A-1)):
                check(a,b,K,L)
    args=(49,49,5,7,68)
    p=grid.bounds(*args)
    cases=[None,(),p._replace(upper=Q(67)),p._replace(grids=()),
           p._replace(grids=(p.grids[0],)*2),
           p._replace(grids=(p.grids[0]._replace(x=True),)),
           p._replace(grids=(p.grids[0]._replace(rows=-1),)),
           p._replace(grids=(tuple.__new__(grid.Grid,()),)),
           tuple.__new__(grid.Packing,())]
    for c in cases:
        assert not grid.verify(*args,c)
        stats['rejected records']+=1
    for key,n in sorted(stats.items()):
        print(key,n)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
