from signed_strip import *
from collections import Counter
from itertools import product
from random import Random
stats=Counter()
rng=Random(329)
for a in [5,9,15,23]:
    for p,q,t,low in product(range(2,6),range(2,6),range(1,a-1),[False,True]):
        if not frame_applies(t,p,q):continue
        F=Framed(a,t,p,q,low)
        U=F.inner_width;V=F.inner_height
        b=a+2
        assert (U%a,V%a,U%b,V%b)==(1,t,b-t,b-1)
        assert sum((U-i*b)%a==0 for i in range(U//b+1))==p
        assert sum((V-i*b)%a==0 for i in range(V//b+1))==q
        D,C=F.offset
        for i,g in enumerate(F.outer):
            assert (g.u-g.x)%g.w==(g.z-g.y)%g.h==0
            for h in F.outer[:i]+[Grid(D,C,D+U,C+V,1,1)]:
                assert h.u<=g.x or g.u<=h.x or h.z<=g.y or g.z<=h.y
        assert F.child_n+sum(g.count for g in F.outer)==F.n
        stats['frame checks']+=1
        R=Pallet(F.W,F.H,a,a+2)
        if isinstance(R.layout,Framed):
            assert R.fits(F.n)
            for i in [0,F.n-1,F.n-F.child_n]:
                x,y,w,h=R.tile(i)
                assert 0<=x<x+w<=F.W and 0<=y<y+h<=F.H
                stats['tile checks']+=1
            stats['actual frames']+=1
for low in [0,1]:
    p=2**70+5;q=2**80+9
    t=2**149+41
    W,H=parameters(t+2,t,p,q,low)
    R=Pallet(W,H,t+2,t+4)
    assert isinstance(R.layout,Framed)
    for i in [0,R.area-1,*[rng.randrange(R.area) for j in range(3)]]:
        x,y,w,h=R.tile(i)
        assert 0<=x<x+w<=W and 0<=y<y+h<=H
        stats['large tile checks']+=1
print('PASS',stats)
