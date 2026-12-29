"""Independent finite tests of the cubic restriction and counting steps.

Enumerate actual torus evaluations and solve for all cubics in small
models over the five-element field. No precomputed nullspaces are used.
"""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import comb, prod

U = (1,2,3,4)


def dot(x, y):
    return sum(a*b for a,b in zip(x,y,strict=True)) % 5


def rank(rows):
    pivots = {}
    for row in rows:
        while any(row):
            i = next(j for j,x in enumerate(row) if x)
            if i not in pivots:
                inv = pow(row[i], -1, 5)
                pivots[i] = [x*inv % 5 for x in row]
                break
            a = row[i]
            row = [(x-a*y)%5 for x,y in zip(row,pivots[i],strict=True)]
    return len(pivots)


def null(forms, degree=3):
    n = len(forms[0])
    mons = list(combinations_with_replacement(range(n),degree))
    assert len(mons)==comb(n+degree-1,degree)
    rows = ([prod(x[i] for i in t)%5 for t in mons]
            for rest in product(U,repeat=n-1)
            if any(dot((1,)+rest,f)==0 for f in forms)
            for x in [(1,)+rest])
    return len(mons)-rank(rows)


def D(x,y):
    return (x**3-x*x*y+x*y*y-y**3)%5


def restrictions():
    for n in (2,3,4,5,6):
        vals = [null([(1,)*n],d) for d in range(4)]
        ordinary = [0]+[comb(n+d-2,d-1) for d in range(1,4)]
        assert vals == ordinary[:3]+[ordinary[3]+int(n==3)]
        print('Single support',n,'dimensions degree 0..3',vals)
    for n,k in [(6,0),(5,1)]:
        forms=[(1,1,1)+(0,)*(n-3),(0,)*(n-3)+(1,1,1)]
        assert null(forms) == n
        print('Two supports, intersection', k, 'only ordinary multiples', n)
    A = (1,1,1,0)
    B = (1,1,0,1)
    vals = [null([A,(1,r,0,1)]) for r in U]
    print('Two supports, two common variables, ratios 1..4',vals)
    assert vals == [5,4,4,4]
    vals = [null([A,B,(1,0,r,s)]) for r,s in product(U,repeat=2)]
    print('Three supports without a common pair, dimensions',sorted(Counter(vals).items()))
    assert vals == [1]*16
    assert D(1,-1)==4 and D(1,0)==1
    assert all((D(u,v)+D(u,-u-v))%5==0 for u,v in product(range(5),repeat=2))
    # Two triples and multiple exceptional factors on a single triple.
    for C in [(1,1,3,0), (1,1,0,2), (1,1,0,3), (1,4,0,0), (1,2,0,0)]:
        forms = [A,B,(1,1,2,0),C]
        assert null(forms)==1
        supp = [x for x in product(U,repeat=4) if D(*x[:2])]
        assert all(all(dot(x,f)!=0 for f in forms) for x in supp)
        assert rank(supp)==3
    print('Four forms, repeated triples and ordinary divisors, five cases, dimension 1 and support rank 3')


def nth(n,d,t):
    def tuples(n,d):
        if n==0:
            yield ()
            return
        for v in reversed(range(min(d,3)+1)):
            for s in tuples(n-1,d-v):
                yield (v,)+s
    return next(row for k,row in enumerate(tuples(n,d),1) if k==t)


def grid():
    for h in range(2,21):
        for r,l,lead,c in [(1,2*h+3,(1,2),10),(2,2*h+4,(2,1,1),27)]:
            n=3*h+r
            v=nth(n,n+2,l)
            assert v == (3,)*h+lead+(0,)*(n-h-len(lead))
            q=4**n-sum(x*4**i for i,x in enumerate(reversed(v)))
            assert 4*q==c*16**h
            if h==2:
                print('Dimension',n,'tuple',v,'bound',q)
    assert nth(5,7,5)==(3,2,2,0,0)
    print('All 38 family tuples checked for 2 <= h <= 20, and the five-coordinate endpoint')


if __name__=="__main__":
    restrictions()
    grid()
