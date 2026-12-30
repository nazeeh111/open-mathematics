"""Small exact and large indexed comparisons for farey_price.py."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random

import farey_price as source


stats = Counter()
rng = Random(68593)


def direct(X,a,b,q,p):
    return max((i*q+j*p,j,i) for j in range(X//b+1) for i in range((X-b*j)//a+1))


def expected(W,H,a,b):
    K = W//b
    if not K or W-K*b>=a:
        return None
    # The ratio is the lowest one making the pure b row optimal.
    z = max(F((W-j*b)//a,K-j) for j in range(K))
    if z<=0:
        return None
    p,q = z.numerator,z.denominator
    Y,L,h = direct(H,a,b,q,p)
    assert direct(W,a,b,q,p)[0]==K*p
    if Y%q==0 and Y//q*a<=H:
        grid = True
    elif K%q==0 and K//q*p*a<=W:
        grid = True
    else:
        if L<q:
            return None
        if p*a>q*b and direct(Y,q,p,a,b)[0]>H:
            return None
        if direct(K*p,q,p,a,b)[0]>W:
            return None
        grid = False
        # A new pure block pulls back to the intended subboard.
        assert direct(L*p,q,p,a,b)[0]<=H-h*a
        assert K>=q and L>=q and h*a+L*b<=H
    r,s = K*p%q,Y%q
    D = min(r*s,(q-r)*(q-s))
    cost = F(K*p*Y-D,p*q)
    assert cost==h*K+F(K*p*L*p-D,p*q)
    return p,q,Y,L,h,grid,cost


def compare(W,H,a,b):
    want = expected(W,H,a,b)
    plan = source._directed(W,H,a,b,False)
    assert (plan is None)==(want is None)
    stats['directed comparisons'] += 1
    if plan is None:
        return
    p,q,Y,L,h,grid,cost = want
    assert (p,q,Y,L,h)==(plan.p,plan.q,plan.Y,plan.L,plan.h)
    assert grid==(plan.rows is not None)
    assert cost==plan.value
    assert source.verify(W,H,a,b,1,plan)
    stats['covered cases'] += 1
    stats['p=q=1'] += int(p==q==1)
    stats['q=1'] += int(q==1)
    stats['reverse support needed'] += int(p*a>q*b and not grid)
    stats['short multiplicity'] += int(W//b<a//gcd(a,b))
    stats['non-grid'] += int(not grid)
    if grid:
        assert cost.denominator==1
        occupied = set()
        for i in range(int(cost)):
            x,y,w,d = plan.tile(i)
            assert (w,d) in ((a,b),(b,a)) and 0<=x<=W-w and 0<=y<=H-d
            for cell in product(range(x,x+w),range(y,y+d)):
                assert cell not in occupied
                occupied.add(cell)
            stats['whole tiles'] += 1
    assert source.decide(W,H,a,b,int(cost)+1) is False
    if grid and cost>0:
        assert source.decide(W,H,b,a,int(cost)) is True
    if stats['covered cases']%7==0 or (p*a>q*b and not grid):
        prices(plan)


def prices(plan):
    """Make every changed residue entry literally, then pull it back."""
    W,H,a,b,p,q = plan.W,plan.H,plan.a,plan.b,plan.p,plan.q
    X,Y = plan.X,plan.Y
    r,s = X%q,Y%q
    chosen = max if r+s<=q else min
    def selected(Z):
        c = [len(range(i,Z,q)) for i in range(q)]
        return {i for i,x in enumerate(c) if x==chosen(c)}
    if not r*s:
        U,V = set(),set()
    else:
        U,V = selected(X),selected(Y)
    m,n = q-len(U),q-len(V)
    R = [[0 if i in U and j in V else m if i in U else n if j in V
          else m+n-q for j in range(q)] for i in range(q)]
    den = m*n*p
    assert all(sum(row)==m*n for A in (R,zip(*R)) for row in A)
    # Compute both changed prefix maps by unbounded knapsack.
    T = [0]
    for k in range(1,max(W,H)+1):
        T.append(max(T[-1],T[k-a]+q if k>=a else 0,T[k-b]+p if k>=b else 0))
    assert T[W]==X and T[H]==Y
    old = [[0]*(H+1) for _ in range(W+1)]
    for x,y in product(range(W),range(H)):
        v = sum(R[i%q][j%q] for i in range(T[x],T[x+1]) for j in range(T[y],T[y+1]))
        old[x+1][y+1] = old[x][y+1]+old[x+1][y]-old[x][y]+v
    assert F(old[W][H],den)==plan.value
    for w,h in ((a,b),(b,a)):
        for x,y in product(range(W-w+1),range(H-h+1)):
            v = old[x+w][y+h]-old[x][y+h]-old[x+w][y]+old[x][y]
            assert v>=den
            stats['individual placements'] += 1
    for _ in range(8):
        i,j = sorted(rng.choices(range(W+1),k=2))
        k,l = sorted(rng.choices(range(H+1),k=2))
        expected = F(old[j][l]-old[i][l]-old[j][k]+old[i][k],den)
        assert plan.box(i,k,j,l)==expected
        stats['physical box sums'] += 1


def run():
    for a,b in product(range(1,10),repeat=2):
        for k in range(1,6):
            W = k*b
            compare(W,W,a,b)
            if W>=a:
                plan = source._directed(W,W,a,b,False)
                assert plan and plan.p*a<=plan.q*b
                stats['squares'] += 1
            compare(W,W+2*a,a,b)
            compare(W+a//2,W+a//2,a,b)
    for _ in range(400):
        compare(rng.randrange(1,26),rng.randrange(1,26),rng.randrange(1,9),rng.randrange(1,9))
    for args in ((33,33,7,11,14),(31,31,7,10,14),(11,11,7,11,1),(20,20,3,5,27)):
        p = source.bound(*args)
        assert p and source.verify(*args,p)
        print(args,p.value,p.p,p.q)
        bad = (None,p._replace(a=False),p._replace(q=0),p._replace(transpose=1),
               p._replace(h=p.h+1),tuple.__new__(source.Price,()),tuple(p))
        for v in bad:
            assert not source.verify(*args,v)
            stats['invalid records'] += 1
    for bits in (10,97,513,2048):
        a = (1<<bits)+1
        K = a-2
        for sign in (1,-1):
            b = (3*a+sign)//2
            X = K*b
            p = source._directed(X,X,a,b,False)
            assert p and p.q==(2 if sign==1 else K)
            assert source.verify(X,X,a,b,1,p)
            assert p.box(0,0,X,X)==p.value
            for i,j in ((0,0),(X-a,X-b),(X//2,X//3)):
                assert p.box(i,j,i+a,j+b)>=1
            if p.rows:
                for i in (0,int(p.value)//2,int(p.value)-1):
                    x,y,w,h = p.tile(i)
                    assert 0<=x<=X-w and 0<=y<=X-h
            stats['max field bits'] = max(stats['max field bits'],X.bit_length())
            stats['max denominator bits'] = max(stats['max denominator bits'],p.q.bit_length())
    for k,v in sorted(stats.items()):
        print(k,v)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    run()
