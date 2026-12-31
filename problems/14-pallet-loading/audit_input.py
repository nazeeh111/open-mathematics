from signed_strip import *
from itertools import product
from collections import Counter
if not __debug__: raise RuntimeError('Enable assertions')
stats=Counter()
for a in [3,5,7,9,13,21,31]:
    for t,p,q,low in product(range(1,a-1),range(1,6),range(1,6),[False,True]):
        b=a+2
        W,H=parameters(a,t,p,q,low)
        f=-1 if low else 1
        assert (W%a,H%a,W%b,H%b)==(f%a,f*t%a,f*t%b,f%b)
        for side,want in [(W,p+1),(H,q+1)]:
            assert sum((side-i*b)%a==0 for i in range(side//b+1))==want
        plan=shortfall(W,H,a,b,t,p,q,low)
        stats['one-below grids']+=len(plan)
        stats['boards']+=1
        P,Q=(q,p) if low else (p,q)
        actual=decide(a,t,p,q,low)
        if P==1:assert actual==(t==1 or (not t%2 and Q>=t//2+int(t%4==0)))
        if Q==1:assert actual==(P>=wide_count(t))
        if P==2 and t%2:assert actual==(t<=4*Q-1)
        if actual and not (P in [1,2] or Q==1 or t<=4):continue
        scale=3
        A,B=scale*H+1,scale*W+2
        R=Pallet(A,B,b*scale,a*scale)
        N=W*H//(a*b)
        assert R.area==N and R.fits(N+1)==False and R.fits(N-1)==True
        assert R.fits(N)==actual
        for j in {0,R.certified//2,R.certified-1}:
            x,y,w,h=R.tile(j)
            assert x%scale==y%scale==0 and {w,h}=={scale*a,scale*b}
            assert 0<=x<x+w<=A and 0<=y<y+h<=B
            stats['scaled indices']+=1
for A,B,a,b,n,ok in [(521,856,13,15,2287,True),(844,509,13,15,2203,True),
                      (676,1123,15,17,2977,False),(443,931,13,15,2115,False),
                      (443,1126,13,15,2558,True)]:
    R=Pallet(A,B,a,b)
    assert R.fits(n)==ok and R.certified==n-1+ok
    occ=set()
    for i in range(R.certified):
        x,y,w,h=R.tile(i)
        assert x>=0 and y>=0 and x+w<=A and y+h<=B and {w,h}=={a,b}
        for u in range(x,x+w):
            for v in range(y,y+h):
                cell=u+A*v
                assert cell not in occ
                occ.add(cell)
        stats['literal tiles']+=1
    stats['literal cells']+=len(occ)
print('PASS',stats)
