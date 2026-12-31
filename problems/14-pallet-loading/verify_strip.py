"""Finite local checks for the formula in signed_strip.py, and physical tests."""
from signed_strip import *
from collections import Counter
from random import Random
if not __debug__:raise RuntimeError('run with assertions')
stats=Counter()
def local(R):
    t,d,s,U,V,Y=R.t,R.d,R.s,R.U,R.V,R.Y
    assert R.profile(0)==[] and R.profile(Y)==[0,U]
    for j in range(Y+1):
        profile=R.profile(j)
        A=R.blocks(j-1)
        C=R.blocks(j)
        if j<Y:
            # Each block toggles the vertical face bit on its x interval.
            flip=set(profile)
            for x,y,u,z,h,v in C:
                assert not any(x<r<u for r in profile)
                assert v==1^sum(r<=x for r in profile)%2
                flip^={x,u}
            assert sorted(flip)==R.profile(j+1)
        spans=A+C
        ys=sorted({u for g in A for u in [g[3]]}|{g[1] for g in C})
        # Just before and after each event in this seam.
        for y in ys:
            below=[g for g in spans if g[1]<y<=g[3]]
            above=[g for g in spans if g[1]<=y<g[3]]
            for on in [below,above]:
                if not on:
                    assert (not below and y==0) or (not above and y==V)
                    continue
                endpoint=0;bit=0
                for x,_,u,_,h,_ in sorted(on):
                    assert h==bit and x>=endpoint
                    bit^=1;endpoint=u
                assert bit
            for k,x in enumerate(profile):
                if x==0 or x==U or y==0 or y==V:continue
                if any(g[0]<x<g[2] for g in below+above):continue
                if any(g[0]<=x<=g[2] and g[1]<y<g[3] for g in spans):continue
                h0=sum(g[2]<=x for g in below)%2
                h1=sum(g[2]<=x for g in above)%2
                assert (h1-h0)*(2*(k%2)-1)>=0
            stats['local events']+=1
        stats['seams']+=1

def sweep(R):
    grids=[g for j in range(R.X if R.wide else R.Y+1) for g in R.grids(j)]+R.extra
    W,H=(R.H,R.W) if R.low else (R.W,R.H)
    events={}
    for k,g in enumerate(grids):
        assert 0<=g.x<g.u<=W and 0<=g.y<g.z<=H
        assert {g.w,g.h}=={R.s,R.d}
        assert (g.u-g.x)%g.w==(g.z-g.y)%g.h==0
        events.setdefault(g.x,[]).append((1,k))
        events.setdefault(g.u,[]).append((0,k))
    assert sum(g.count for g in grids)==R.n
    active=set()
    gaps=set()
    xx=sorted(events)
    for x,u in zip(xx,xx[1:]):
        for flag,i in events[x]:
            if flag:active.add(i)
            else:active.remove(i)
        base=0
        for y,z in sorted((grids[i].y,grids[i].z) for i in active):
            if y!=base:
                assert y-base==u-x==1
                gaps.add((x,base))
            base=z
        assert base==H
    assert len(gaps)==R.t
    a=min(R.d,R.s);b=a+2
    if R.low:gaps={(y,x) for x,y in gaps}
    assert {(x%a,y%a) for x,y in gaps}=={((int(-R.low))%a,(j if not R.low else -j-1)%a) for j in range(R.t)}
    assert {(x%b,y%b) for x,y in gaps}=={((j if not R.low else -j-1)%b,int(-R.low)%b) for j in range(R.t)}
    if R.t<=8 and a<=13:
        order=[]
        for j,n,_,_,_ in R.groups:
            for r in range(n):order.extend(R.grids(j+4*r))
        order.extend(R.extra)
        k=0
        for g in order:
            for r in range(g.count):
                x,y,w,h=g.at(r)
                assert R.tile(k)==((y,x,h,w) if R.low else (x,y,w,h))
                k+=1
        assert k==R.n
        stats['literal ranks']+=k
    stats['boards']+=1;stats['grids']+=len(grids);stats['holes']+=len(gaps)

if __name__=='__main__':
    for t in range(1,82):
        for low in [False,True]:
            p,q=1,threshold(t)
            if q is None:p,q=2,(t+4)//4
            if low:p,q=q,p
            R=Reader(t+3-t%2,t,p,q,low)
            local(R);sweep(R)
            if t>=4 and not t%2:
                ps,qs=2,seven_height(t)
                if low:ps,qs=qs,ps
                J=Reader(t+3,t,ps,qs,low)
                assert J.seven
                local(J);sweep(J)
            if t>=4:
                p1,q1=(1,wide_count(t)) if low else (wide_count(t),1)
                W=Reader(t+3-t%2,t,p1,q1,low)
                if W.wide:
                    tagged=set()
                    for i in range(W.X):
                        assert sorted(tagged)==widetags(t,i),(t,i,tagged,widetags(t,i))
                        for j,c,k,l in column(t,i):
                            v=int(c in 'UB')
                            tagged^={(j,l+v-1),(j+1,l-v)}
                    assert sorted(tagged)==widetags(t,W.X)
                    sweep(W)
            sweep(Reader(2**83+1,t,p+3,q+2,low))
    print('Small cases passed',stats,flush=True)
    rng=Random(329)
    for t in [2**k+eps for k in [12,40,170] for eps in [0,1,2,3,5,7]]:
        for low,wide in [(False,False),(True,False),(True,True),(False,True)]:
            R=Reader(2*t+17,t,1 if low and wide else t,1 if wide and not low else t,low)
            for j,n,c,d,start in R.groups:
                for i in {0,n-1,rng.randrange(n)}:
                    gs=list(R.grids(j+4*i))
                    assert sum(g.count for g in gs)==c+i*d
                    k=start+i*c+i*(i-1)//2*d
                    for g in gs:
                        for r in {0,g.count-1}:
                            x,y,w,h=g.at(r)
                            assert R.tile(k+r)==((y,x,h,w) if low else (x,y,w,h))
                            stats['large ranks']+=1
                        k+=g.count
    for t in [12*(2**170)+r for r in (6,8,10,12,14,16)]:
        for low in [True,False]:
            R=Reader(2*t+17,t,seven_height(t) if low else 2,
                     2 if low else seven_height(t),low)
            assert R.seven
            for j,n,c,d,start in R.groups:
                for i in {0,n-1,rng.randrange(n)}:
                    gs=list(R.grids(j+4*i))
                    assert sum(g.count for g in gs)==c+i*d
                    k=start+i*c+i*(i-1)//2*d
                    for g in gs:
                        for r in {0,g.count-1}:
                            x,y,w,h=g.at(r)
                            assert R.tile(k+r)==((y,x,h,w) if low else (x,y,w,h))
                            stats['large seven-column ranks']+=1
                        k+=g.count
    print('PASS',stats)
