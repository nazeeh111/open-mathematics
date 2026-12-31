"""Direct tests of sign interchange, improved obstruction and strip breakpoints."""
from signed_strip import *
from itertools import product
from collections import Counter
from random import Random
from bisect import insort,bisect_left

if not __debug__:raise RuntimeError("Run without -O")
stats=Counter()
rng=Random(346)

def sweep(W,H,a,b,items):
    points=[]
    for x,y,w,h in items:
        assert 0<=x<x+w<=W and 0<=y<y+h<=H and {w,h}=={a,b}
        points.append((x,1,y,y+h))
        points.append((x+w,0,y,y+h))
    active=[]
    for x,start,y,z in sorted(points):
        k=bisect_left(active,(y,z))
        if start:
            assert not k or active[k-1][1]<=y
            assert k==len(active) or active[k][0]>=z
            insort(active,(y,z))
        else:
            assert active.pop(k)==(y,z)
    assert not active
    stats['literal checks']+=len(points)//2

def trial(a,t,p,q,flip,expected,dense=False):
    b=a+2
    P,Q=(q,p) if flip else (p,q)
    W,H=parameters(a,t,P,Q,flip)
    plan=Pallet(W,H,a,b)
    N=W*H//(a*b)
    assert plan.fits(N)==expected and plan.fits(N-1)
    assert plan.certified==N-1+expected and not plan.fits(N+1)
    if dense:sweep(W,H,a,b,[plan.tile(i) for i in range(plan.certified)])
    else:
        for k in (0,plan.certified-1,rng.randrange(plan.certified)):
            x,y,w,h=plan.tile(k)
            assert {w,h}=={a,b} and 0<=x<x+w<=W and 0<=y<y+h<=H
            stats['sample ranks']+=1
    stats['area-floor tests']+=1

# Check the stronger bound on both signs. Its exclusion is independent of
# the old test; a returned certificate here has one fewer tile than N.
for p,q,e,flip in product(range(2,13),range(2,13),range(2),range(2)):
    t=(2*p-1-e)*(2*q-1+e)+3
    trial(t+3-e,t,p,q,flip,False,p==q==3)
    stats['strict bound']+=1
for q in [1,*range(2,15),2**90+7,2**183+2]:
    for e,flip in product(range(2),repeat=2):
        m=(4*q-1 if e else max(2,6*q-4-2*(q%2)))
        for t in sorted({m,m+2,max(2+e,m-2)}):
            trial(t+3-e,t,2,q,flip,t<=m,q<=3)
            stats['p=2 boundary']+=1
for r in range(1,140):
    t=2*r
    assert seven_height(t)==next(q for q in range(1,r+3)
                               if t<=max(2,6*q-4-2*(q%2)))
    for q in range(1,30):
        assert decide(t+3,t,2,q)==(q>=seven_height(t))
        assert decide(t+3,t,q,2,True)==(q>=seven_height(t))
        stats['even threshold equivalences']+=2
print('PASS',stats)
