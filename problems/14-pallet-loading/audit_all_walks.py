"""Independent exact replays for all-walks.tex. Use Python 3.10+ with assertions."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random
from unittest.mock import patch

import all_walks as joint
import layered_flows as prior
from gap_return import gap_plan

rng = Random(192399)
stats = Counter()


def arithmetic():
    for _ in range(4000):
        n = rng.randrange(80)
        a = rng.randrange(1, 57)
        p, t = rng.sample(range(-125, 125), 2)
        y = [(p*i+t)//a for i in range(n)]
        assert joint._moments(n, a, p, t) == (
            sum(y), sum(i*k for i, k in enumerate(y)), sum(k*(k-1)//2 for k in y))
        c, d, e, f = rng.choices(range(-15,16), k=4)
        if rng.randrange(4) == 0:
            c = 0
        l, r = sorted(rng.choices(range(-30, 90), k=2))
        def value(i):
            return ((c*i+d)*i+e)*i+f
        assert value(joint._arg_min(value,l,r)) == min(map(value,range(l,r+1)))
        stats["cubic and moment pairs"] += 1

    for n in (2**256+9, 2**2048+1):
        # A descending run of n multiples with a known polynomial sum.
        y = joint._moments(n, n+1, -n-1, n*(n+1))
        assert y == (n*(n+1)//2, n*(n-1)*(n+1)//6, n*(n-1)*(n+1)//6)
        for sign in (-1,1):
            def cubic(i):
                return (i-n)**2*(3*n+sign*(i-n))
            assert joint._arg_min(cubic,0,2*n)==n


def family(h, extra=20):
    delta = 2*h+1
    q = 2*h-1
    L = delta**2
    a = 5*L+2
    b = h*a+L
    F = q*L-2*h
    D = a+2*L-delta
    H = 7*h*b-F
    E = 4*h+1
    p = 1+(D*pow(b,-1,a)-1)%a
    Q0 = 3+(q-1)*p
    Q = Q0+((E+7*h*D)*pow(b,-1,a)-Q0)%a+extra*a
    return Q*b-D, H, a, b


def windings(t):
    z = t**3+2*t
    L = t*t+1
    a = z*L+1
    b = 2*a+L
    m = t*z+t
    D = a+t*L-1
    return (m-1)*b-D, (m+1)*b-t**3, a, b


def physical(raw, p, literal=False):
    A,B,x,y = raw
    g = gcd(x,y)
    boxes, count = [], 0
    for i in range(p.slots):
        box = p.grid_at(i)
        if box is None:
            continue
        u,v = g*box.x,g*box.y
        w,h = g*box.w,g*box.h
        n,m = box.columns,box.rows
        assert n>0 and m>0
        assert (w,h) in ((x,y),(y,x))
        assert 0<=u<u+n*w<=A and 0<=v<v+m*h<=B
        boxes.append((u,u+n*w,v,v+m*h))
        count += n*m
    assert count==p.upper
    for j,(l,r,b,t) in enumerate(boxes):
        for L,R,B,T in boxes[:j]:
            assert r<=L or R<=l or t<=B or T<=b
    stats["full grid lists"] += 1
    stats["grids"] += len(boxes)
    if not literal:
        return
    # Recheck a raw board tile by tile with a horizontal sweep.
    events = []
    for i in range(p.slots):
        s = p.grid_at(i)
        if s is None:
            continue
        for j,k in product(range(s.columns), range(s.rows)):
            u,v = g*(s.x+j*s.w),g*(s.y+k*s.h)
            events.append((u,1,v,v+g*s.h))
            events.append((u+g*s.w,-1,v,v+g*s.h))
    assert len(events)==2*p.upper
    active=set()
    for _,sign,b,t in sorted(events):
        if sign<0:
            active.remove((b,t))
        else:
            assert all(t<=B or T<=b for B,T in active)
            active.add((b,t))
    assert not active
    stats["individual tiles"] += p.upper


def status(raw, expected, rational=None, expand=False, literal=False):
    p = joint.bounds(*raw)
    assert p and p.upper==expected and p.exact
    if rational:
        r = replace(p,numerator=rational[0],denominator=rational[1])
        assert joint.check_bound(*raw,r)
    # A verifier may neither reoptimize the cutoff nor visit a grid.
    with patch.object(joint._Test, "search", side_effect=AssertionError), \
         patch.object(prior.Layout, "grid_at", side_effect=AssertionError):
        bits = joint.encode(*raw,p)
        assert len(bits)==1+2*(15*max(raw).bit_length()+5)
        assert joint.read(*raw,bits)==p
        assert joint.verify(*raw,expected,p)
        assert joint.verify(*raw,1,p)
        assert not joint.verify(*raw,expected+1,p)
    assert joint.decide(*raw,expected) is True
    assert joint.decide(*raw,expected+1) is False
    for bad in (None,bits[:-1],bits+"1",bits[:-2]+"xx","0"*len(bits)):
        assert joint.read(*raw,bad) is None
    for bad in (None,object.__new__(joint.Joint),
                replace(p,numerator=True),replace(p,denominator=0),
                replace(p,layout=replace(p.layout,E=p.layout.E+1)),
                replace(p,layout=object.__new__(prior.Layout)),
                replace(p,numerator=1<<joint._width(*raw))):
        assert not joint.check_bound(*raw,bad)
    if expand:
        physical(raw,p,literal)
    stats["exact boards"]+=1
    stats["maximum target bits"]=max(stats["maximum target bits"],expected.bit_length())
    if p.slots:
        for i in {0, p.slots//2, p.slots-1, p.slots-3, p.slots-5}:
            s = p.grid_at(i)
            if s is None:
                continue
            g = gcd(raw[2],raw[3])
            assert 0<=s.x<s.x+s.columns*s.w<=raw[0]//g
            assert 0<=s.y<s.y+s.rows*s.h<=raw[1]//g
            stats["indexed grids"]+=1
    return p


def illustrations():
    assert family(2)==(776564,3835,127,279)
    for sample, target, pair in ((family(2),84048,(3,1)),
                                 ((12306,1297,43,93),3990,(7,2)),
                                 ((2990649,10312,257,546),219776,(13,2)),
                                 (windings(4),171384,(17,4))):
        W,H,a,b = sample
        assert prior._read(*sample,False) is None
        assert W*H//(a*b)==target+1
        for swap,flip,g in product((False,True),(False,True),(1,13)):
            A,B = (H,W) if flip else (W,H)
            x,y = (b,a) if swap else (a,b)
            raw = (g*A+g-1,g*B+g//2,g*x,g*y)
            p = status(raw,target,pair,True,raw==sample and target<=85000)
            if raw==sample:
                print(sample, target, "at", pair, "in", p.slots, "slots")
    p = joint.bounds(*family(2))
    a = p.layout
    assert (a.z,a.h,a.q,a.E,a.B)==(5,2,3,9,13)
    assert a.W*a.H-84049*a.a*a.b==172*71+9*279
    for t in range(5):
        offsets=[i for i in range(172) if (279-172+i-t)%127==0]
        assert offsets==[20+t,147+t]
    raw=(2990649,10312,257,546)
    p=joint.bounds(*raw)
    for s in ((10,1),(7,2)):
        assert not joint.check_bound(*raw,replace(p,numerator=s[0],denominator=s[1]))


def growth():
    for h in (2,3,4,5,7,12,41,129,2**20+1,2**75+3,2**181+1):
        raw = family(h)
        W,H,a,b = raw
        p = status(raw,W*H//(a*b)-1,(3,1),h<70)
        assert p.layout.B==6*h+1 and p.layout.E==4*h+1
        assert p.slots==3*(2*h-1)+4
        assert prior._read(*raw,False) is None
        # At the fixed scale 1/(2h), the best possible comparison has zero slack.
        for s in (Fraction(5,2),Fraction(3),Fraction(3)+Fraction(1,2*h)):
            assert 2*(s-3)-(2*h-1)*max(0,s-3)<=0
    for t in (4,5,8,17,61,2**17+1,2**128+1,2**257+1,2**1024):
        raw=windings(t)
        W,H,a,b=raw
        p=status(raw,W*H//(a*b)-1,(t*t+1,t),t<70)
        assert prior._read(*raw,False) is None
        assert p.layout.B==t*t+1 and p.layout.E==t*t and p.slots==3*t+4
    # Two examples in the long-board range with no traversal of the schedule.
    for d in (43,128):
        W,H,a,b = family(2)
        D,F=-W%b,-H%b
        b=4*a**3+d*a+b%a
        H=14*b-F
        Q=800*a**4+1
        Q+=((9+14*D)*pow(b,-1,a)-Q)%a
        raw=(Q*b-D,H,a,b)
        p=status(raw,raw[0]*H//(a*b)-1,(3,1))
        old=gap_plan(*raw)
        sch=joint.schedule(*raw)
        assert sch.count==old.lower==p.upper
        for i in (0,sch.moves//2,sch.moves-1):
            assert sch.parts(i)>0
            z=sch.grid_at(i,0,0)
            if z is not None:
                assert z.x>=0 and z.y>=0 and z.x+z.columns*z.w<=raw[0]
                assert z.y+z.rows*z.h<=raw[1]
                stats["long probes"]+=1



def direct(raw):
    """Separate all affine constraints literally on small data."""
    W,H,a,b=raw
    D,F=(-W)%b,(-H)%b
    beta=H*pow(b,-1,a)%a
    m=(H+F)//b-beta
    if not (0<D and 0<F and D+F<=b and 1<=beta<m<=a):
        return None
    L,k=min((i*b%a,i) for i in range(1,beta+1))
    tau,z=min(((-i*b)%a,i) for i in range(1,m))
    if z<=beta or z*L+k*tau!=a:
        return None
    h,q=(m*L-k*F)//a,(m*tau+z*F)//a
    if min(h,q)<1 or h*z+q*k!=m or q*L-h*tau!=F:
        return None
    E=(W*H-D*F)//b%a
    theta=h*tau
    if not theta<=E<min(D,b-D-F):
        return None
    V=E//tau
    U=(E-theta)//L
    d=h+(k*b-L)*(q+U)//(z*b+tau)
    distances=[min((j*b-D)%a,(D-j*b)%a) for j in range(1,a+1)]
    if E>=min(j*theta+x for j,x in enumerate(distances,1)):
        return None
    j0=distances.index(0)+1
    # Enumerate every nonnegative-hinge prefix of G, independently of the hull.
    peaks=[(sum((p+i*b-D)%a==0 for p in range(D)),i+1)
           for i in range(1,j0-1)]
    lines=[(sum(c for c,t in peaks[:i]),sum(c*t for c,t in peaks[:i]))
           for i in range(len(peaks)+1)]
    intervals=[]
    for flat in (True,False):
        lo,hi=Fraction(V,h),Fraction(j0)
        for v in range(h,V+1):
            for y in {0,min(L*U,E-v*tau)}:
                f=(z-beta)*L-k*y*(2*v-1+(v-h)*(2*d+1))
                if f<=0:
                    return None
                lam=E-v*tau-y
                for j,delta in enumerate(distances[:j0-1],1):
                    caps=[(D,j*D)] if flat else ((C*delta,T*delta) for C,T in lines)
                    for C,T in caps:
                        slope=f*h*(delta-lam)-k*(L*q+y)*C
                        const=f*(j*h*lam-v*delta)+k*(L*q+y)*T
                        if slope>0:
                            lo=max(lo,Fraction(-const,slope))
                        elif slope<0:
                            hi=min(hi,Fraction(-const,slope))
                        elif const<=0:
                            lo=hi
                        stats["separating lines"]+=1
            if lo>=hi:
                break
        if lo<hi:
            intervals.append((lo,hi))
    stats["viable intervals"]+=bool(intervals)
    stats["nonzero U"]+=U>0
    stats["literal comparisons"]+=1
    return intervals or None


def search():
    for _ in range(670):
        h=rng.randrange(1,4)
        tau=rng.randrange(1,4)
        L=h*tau+rng.randrange(1,7)
        if gcd(tau,L)!=1:
            continue
        z=rng.randrange(2,12)
        beta=rng.randrange(1,z)
        q=rng.randrange(1,5)
        a=z*L+tau
        if gcd(a,beta)>1:
            continue
        b=rng.randrange(3,7)*a+L
        m=h*z+q
        H=(m+beta)*b-q*L+h*tau
        D=a+rng.randrange(a)
        E=rng.choice([h*tau,h*tau+L,2*h*tau,2*h*tau+1])
        Q=4*a+((E+D*(m+beta))*pow(H,-1,a))%a
        args=Q*b-D,H,a,b
        intervals=direct(args)
        z0=joint._test(*args,False)
        s=z0.search() if z0 else None
        assert bool(s)==bool(intervals),(args,s,intervals)
        if s is not None:
            assert z0.passes(s)
            assert any(lo<s<=hi for lo,hi in intervals)
            stats["different cutoff"]+=s!=Fraction(z0.p.B,z0.p.h*z0.p.tau)
    assert stats["literal comparisons"] and stats["nonzero U"]
    assert stats["different cutoff"]


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Please run with assertions enabled.")
    arithmetic()
    illustrations()
    growth()
    search()
    print(dict(stats))
