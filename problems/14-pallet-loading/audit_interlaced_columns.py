"""Independent, optional checks of the interlaced test and generated layouts."""
from collections import Counter
from itertools import combinations
from math import gcd
from random import Random

from audit_turns import check
from interlaced_columns import Schedule, bounds, verify, _missing, _groups
from test_interlaced_columns import boxes, family


def nearby_probes():
    """Check the endpoint argument independently of the packing schedules."""
    total=Counter()
    for a in range(3,10):
        for b in range(a+1,19):
            if gcd(a,b)!=1:
                continue
            for D in range(1,b-1):
                h,delta=divmod(D,a)
                for e in range(min(delta,a-delta,b-D-1)):
                    for forbidden in combinations(range(b),e):
                        bad=set(forbidden)
                        clean=[i for i in range(D,b) if i not in bad]
                        left,right=clean[-1]-b,clean[0]
                        r=next(r for r in range(delta)
                               if bad.isdisjoint(range(r,D,a)))
                        Y=tuple(range(r,D,a))
                        r=next(r for r in range(right-h*a,a+left+1)
                               if bad.isdisjoint(range(r,D,a)))
                        X=(left,*range(r,D,a),right)
                        assert len(Y)==h+1 and len(X)==h+2
                        assert all(0<v-u<=a for u,v in zip(X,X[1:]))
                        assert all(i%b not in bad for i in X+Y)
                        for x in range(1-a,D):
                            y_hits=sum(x<=j<x+a for j in Y)
                            x_hits=sum(x<=j<x+a for j in X)
                            assert y_hits<=1 and y_hits<=x_hits
                            total["intervals"]+=1
                            total["multiple_X"]+=int(y_hits and x_hits>1)
                        total["dirty_sets"]+=1
                        if b-D<a or (b-D<2*(a-delta) and 2*e>=a-delta):
                            total["outside_old_guard"]+=1
    return total


def shifted_points(A,B,a,b,layout,expected):
    """Check all sample counts in the actual individual columns of small strips."""
    t=layout.t
    assert not t.flip and t.beta==1 and t.excess==0
    vert=[0]*(A+1)
    horiz=[0]*(A+1)
    for g in boxes(layout):
        tally=vert if g.w==a else horiz
        tally[g.x]+=g.rows
        tally[g.x+g.w*g.columns]-=g.rows
    for arr in (vert,horiz):
        for i in range(1,A):
            arr[i]+=arr[i-1]
    holes=[B-vert[x]*b-horiz[x]*a for x in range(A)]
    assert min(holes)>=0 and sum(holes)==A*B-expected*a*b==t.D*t.F
    assert all(sum(holes[i::b])==t.F*(i<t.D) for i in range(b))
    checks=0
    for s1 in {t.delta,(t.delta+a-1)//2,a-1}:
        total=0
        for j in range(t.Q+1):
            Y=[j*b+l*a for l in range(t.h+1)]
            X=[j*b+s1+l*a for l in range(-1,t.h+1)]
            diff=lambda row,empty: sum(row[x] for x in Y)-sum(row[x] if 0<=x<A else empty for x in X)
            g=diff(vert,1)+1
            w=diff(holes,0)
            assert g<=1
            R,rem=divmod(t.L*g-w,a)
            assert not rem
            assert t.tau*R<=sum(holes[x] for x in X if 0<=x<A)
            total+=R
            checks+=1
        assert total==t.n
    return checks


def examples():
    yield 382,193,9,31
    yield 391,193,9,31
    yield 314375011,3021,5,503
    yield 362564,351,5,58
    yield 393757,381,5,63
    for many in (False,True):
        for r in range(4 if many else 2,10):
            for wide in (False,True):
                yield family(r,wide,many=many)[0]


def candidates(limit):
    rng=Random(270391)
    count=0
    while count<limit:
        a=rng.randrange(4,30)
        b=rng.randrange(2*a,64*a)
        if gcd(a,b)!=1:
            continue
        beta=rng.randrange(1,(a-1)//2+1)
        m=rng.randrange(beta+1,a)
        F=(-m*b)%a
        if rng.randrange(2):
            F+=a*rng.randrange(0,min(m,1+(b-F-1)//a))
        if b-F<2:
            continue
        D=rng.randrange(1,b-F)
        if D%a==0:
            continue
        Q=rng.choice((a,2*a,5*a*a,20*a**3,200*a**4))+rng.randrange(a)
        args=(Q*b+D,(beta+m)*b+F,a,b)
        u,p=bounds(*args)
        if not p or p.board.flip:
            continue
        count+=1
        yield args


def audit():
    total=Counter()
    caps=Counter()
    for i,args in enumerate((*examples(),*candidates(1800))):
        W,H,a,b=args
        upper,p=bounds(*args)
        assert p and verify(*args,p.count,p)
        t=p.board
        assert not t.flip
        assert (t.L,t.k)==min((-b*i%a,i) for i in range(1,t.beta+1))
        assert (t.tau,t.z)==min((b*i%a,i) for i in range(1,t.beta+1))
        assert p.count<=upper<=t.upper
        if t.h:
            for order in (-1,1):
                rem=t.n
                need=0
                for length,step in _groups(t,order):
                    for _ in range(length):
                        qi=(rem*t.tau+t.L-1)//t.L
                        rem-=step
                        need+=max(0,(qi*t.L-rem*t.tau-t.F+b-1)//b)
                assert not rem and need==_missing(t,order)
                total["margins"]+=1
        if upper<t.upper:
            total["exclusions"]+=1
            total["with_excess"]+=int(t.excess>0)
        total["boards"]+=1
        total["exact"]+=int(p.count==upper)
        if i>=33 and caps[p.method]>=18:
            continue
        if i>=33 and p.method=="correction" and t.beta*t.a>48:
            continue
        if i>=33 and p.method=="packets" and t.q+t.n>14:
            continue
        s=Schedule(*args,plan=p)
        G=list(boxes(s))
        check(*args,p.count,G)
        total["grids"]+=len(G)
        total["layouts"]+=1
        caps[p.method]+=1
        if (W<2000000 and t.beta==1 and p.count==t.upper
                and not t.excess and b-t.D>=a):
            total["sample_probes"]+=shifted_points(*args,s,p.count)
        if p.method=="sweep" or p.method=="packets":
            for j in range(s.T):
                assert s._focus(s._rank(j))==j
    print("Counts",dict(total))
    print("Layout methods",dict(caps))
    print("Endpoint comparisons",dict(nearby_probes()))


if __name__=="__main__":
    audit()
