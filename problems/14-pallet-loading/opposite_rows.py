"""A direct indexed witness for the relaxation after interchanging axes."""
from fractions import Fraction as F
from collections import Counter,defaultdict

def at(d,l,u,i):
    if any(type(x) is not int for x in (d,l,u,i)) or not 1<=l<=d<=u:
        raise ValueError
    t=2*d+l
    a,b=3*u+1,4*u+1
    if not 0<=i<10*t:
        raise IndexError
    if i<4*t:
        k,col=divmod(i,4)
        r=k//3 if k<3*l else (k-l)//2
        return 3*k*b+r+col*a,a,2
    z,col=divmod(i-4*t,3*t)
    k=col//3
    gaps=min(l,max(0,(k-1-z)//3+1))
    gaps+=min(d-l,max(0,(k-3*l-1)//2+1))
    return b*col+gaps,b,3

def check(d,l,u):
    t=2*d+l
    a,b=3*u+1,4*u+1
    W=3*t*b+d
    H=3*a+b
    assert (W//b,H//b)==(3*t,3)
    # Forward list construction and an independent linear sweep.
    intervals=[]
    gaps=[[],[]]
    x=0
    for r in range(d):
        n=2+int(r<l)
        for j in range(n):
            if j:
                x-=1
                if j==1:gaps[0].append(x)
                if j+1==n:gaps[1].append(x)
            for _ in range(4):
                intervals.append((x,a,2))
                x+=a
    assert x==W
    for group in gaps:
        x=0
        for g in group+[W]:
            assert (g-x)%b==0 and x<=g
            while x<g:
                intervals.append((x,b,3))
                x+=b
            x+=1
        assert x==W+1
    assert len(intervals)==10*t
    events=defaultdict(Counter)
    for i,rec in enumerate(intervals):
        assert at(d,l,u,i)==rec
        x,h,p=rec
        events[x][h]+=p
        events[x+h][h]-=p
    assert sum(s for x,h,s in intervals)==26*t
    assert min(events)==0 and max(events)==W
    active=Counter()
    histogram=Counter()
    for x,k in sorted(events.items()):
        active.update(k)
        if x==W:assert active[a]==active[b]==0
        else:
            assert (active[a],active[b]) in ((2,6),(4,0),(4,3))
            histogram[active[a],active[b]]+=1
    assert histogram[4,0]==d-l and histogram[4,3]==2*l
    assert b+3*a==H and 3*b<=H
    # Direct proof of the prefix caps on the exact board.
    assert max(3*((W-i*b)//a)+4*i for i in range(W//b+1))==12*t
    assert max(3*((H-i*b)//a)+4*i for i in range(H//b+1))==13
    return len(intervals)

if __name__=='__main__':
    if not __debug__:raise RuntimeError
    n=r=0
    for d in range(1,31):
        for l in range(1,d+1):
            for u in {d,d+1,3*d+2,2**129+d}:
                n+=1
                r+=check(d,l,u)
    big=0
    for d in (2**100+4, 2**1024+7,2**4096+9):
        for l in (1,d//2,d-1,d):
            for u in (d,d*d):
                t=2*d+l
                W=3*t*(4*u+1)+d
                for i in {0,4*t-1,4*t,7*t-1,7*t,10*t-1,12*l-1,12*l}:
                    x,h,p=at(d,l,u,i)
                    assert 0<=x<=W-h and p in (2,3)
                    big+=1
    print('Transposed optimum N confirmed.',n,'boards,',r,'indexed intervals,',big,'large lookups.')
