"""Exact replay for residue_schedule.py. Run with assertions enabled.

The audit expands small tables and grids only. It exercises indexed access
on larger boards and computes a small exhaustive recurrence separately.
"""
from collections import Counter
from fractions import Fraction
from math import ceil, gcd
from random import Random

import residue_schedule as reader


def board(z,h,d,L):
    """A strict board with d*Lambda = L+1/J and m0=n0=1."""
    R=2*z-h
    T=3*R-z
    e=d*R+L
    J=d*R*T+1
    b=e*J+1
    a=b+e
    Z=a*J
    W=4*a*b-(R+T)*d*Z-d*R
    H=R*a+T*b
    n,k=divmod(W*H,a*b)
    assert k==d*R*T*e and 0<k<min(a,b)
    assert Z%b==b-1 and gcd(a,b)==1 and a*b-d*R*Z==L*Z+a
    return W,H,a,b,n


def feasible(z,h,d,L):
    """Literal reachability with unscaled integer numerators.

    Alongside the two steps, allow a first-to-third level jump with
    no positive second-level increment and at most one incoming offset.
    """
    Z=d*z
    D=d*(z-h)
    H=d*h
    states={(0,0)}
    for _ in range(z):
        result=set()
        for a,b in states:
            for t in range(D-L,L+1):
                x,y=a+t,b+D-t
                if 0<=x<=y<=Z:
                    if y<Z:result.add((x,y))
                    elif x<Z:result.add((0,x))
                    else:result.add((0,0))
            if a and b>=Z-L:
                S=a+b-H
                for x in range(max(0,S-a),min(L,S//2)+1):
                    if S-x<=a:result.add((x,S-x))
            if a==0 and D+b<=Z and D<=2*L:
                result.add((0,(D+b)%Z))
        states=result
        if not states:return False
    return (0,0) in states


def replay(z,h,d,stats):
    """Replay the recurrence and assemble columns independently of cell()."""
    lo,hi=reader.bounds(z,h,d)
    D=z-h
    R=z+D
    T=3*R-z
    table=reader.Table(z,h,d)
    assert lo==(d*z+1)//2 and hi>=lo
    assert 2*hi+d*(hi//d)>=d*(2*D-1)
    assert hi==lo or 2*(hi-1)+d*((hi-1)//d)<d*(2*D-1)
    if D<=3*h+2:assert hi==lo
    if z<=16 and d<=4:
        assert feasible(z,h,d,hi)
        assert not feasible(z,h,d,hi-1)
        stats["explicit policy thresholds"]+=1
    columns=[]
    bottom=R
    row_levels=[0]*R
    row_offsets=[0]*R
    for k in range(z):
        first,u,t,levels,v=table.block(k)
        u=[int(d*x) for x in u]
        v=[int(d*x) for x in v]
        assert len(u)==len(v)==len(t)==len(levels) in (3,4)
        assert 0<=first and first+len(u)==bottom
        assert row_levels[first:bottom]==list(t) and row_offsets[first:bottom]==u
        assert all(0<=x<=y<=z*d for x,y in zip(u,v))
        assert all(x<y<=3 for x,y in zip(t,levels))
        assert all(x<=y for x,y in zip(u,u[1:]))
        assert all(x<=y for x,y in zip(levels,levels[1:]))
        assert sum(v)-sum(u)==R*d
        assert all(s*hi+a<=S*hi+b for s,S,a,b in zip(levels,levels[1:],v,u[1:]))
        assert v==sorted(v) and v[-1]==z*d
        assert table.start(k)==len(columns)
        assert tuple(x*d for x in table.state(k))==tuple(([0,0]+[x for x in u if x])[-2:])

        def singleton(i):
            col=[0]*R
            col[first+i]=d*R
            columns.append(col)

        for enter in sorted(set(t),reverse=True):
            for w in range(enter+1,4):
                for i,b in enumerate(levels):
                    if t[i]==enter and w<b:singleton(i)
        prefix=0
        for i in range(len(u)-1):
            col=[0]*R
            prefix+=v[i]-u[i]
            col[first+i:first+i+2]=[d*R-prefix,prefix]
            columns.append(col)
        for w in range(1,4):
            for i,b in enumerate(levels):
                if v[i]==d*z and w>b:singleton(i)
        for i,y in enumerate(v):
            row_levels[first+i]=3 if y==d*z else levels[i]
            row_offsets[first+i]=y
        bottom-=v.count(d*z)
        stats["blocks"]+=1

    assert table.start(z)==len(columns)==T and bottom==0
    assert all(y==d*z for y in row_offsets)
    rows=[0]*R
    last=[(0,0)]*R
    for j,col in enumerate(columns,1):
        Q=0
        prev=(0,0)
        for i,c in enumerate(col):
            height=rows[i]+Q+c
            ell=ceil(Fraction(height,R*d))
            off=ell*R*d-height
            assert 0<=off<=d*z
            assert last[i][0]<=ell and last[i][1]<=off
            assert prev[0]<=ell and prev[0]*hi+prev[1]<=ell*hi+off
            if z<=10 or (i+3*j)%37==0:
                value,P,U,s,f=table.cell(i+1,j)
                assert (d*value,d*P,d*U,s,d*f)==(c,rows[i],Q,ell,off)
                stats["indexed cells"]+=1
            last[i]=prev=(ell,off)
            rows[i]+=c;Q+=c
            stats["table cells"]+=1
            stats["nonintegral entries"]+=int(c%d!=0)
        assert Q==R*d
    assert rows==[T*d]*R


def literal(args,stats):
    """Check that the grids in original coordinates have disjoint interiors."""
    A,B,u,v,n=args
    p=reader.decide(*args)
    assert reader.verify(*args,p)
    assert p==reader.decide(*args,fractional=True)
    layout=p.layout()
    assert layout.n==n
    g=p.scale
    boxes=[]
    count=0
    for kind,r,s in (("M",p.R,p.T),("C",p.T,p.R)):
        for i in range(1,r+1):
            for j in range(s+1):
                x,y,c,t,w,h=layout.grid(kind,i,j) if kind=="M" else layout.grid(kind,j,i)
                if p.transpose:x,y,w,h,c,t=y,x,h,w,t,c
                x,y,w,h=g*x,g*y,g*w,g*h
                assert c>=0 and t>=0 and min(x,y)>=0 and (w,h) in ((u,v),(v,u))
                assert x+c*w<=A and y+t*h<=B
                if not c*t:continue
                for X,Y,L,H in boxes:
                    assert X+L<=x or x+c*w<=X or Y+H<=y or y+t*h<=Y
                boxes.append((x,y,c*w,t*h))
                if len(boxes)%17==1:
                    assert layout.tile(count+1)==(x,y,w,h)
                    assert layout.tile(count+c*t)==(x+(c-1)*w,y+(t-1)*h,w,h)
                    stats["grid endpoint queries"]+=2
                count+=c*t
    assert count==n
    stats["grids"]+=len(boxes)
    stats["layouts"]+=1


def cases(stats):
    for z in range(4,20):
        for h in range(1,(z-1)//3+1):
            if gcd(z,h)>1:continue
            for d in (1,2,3,5):
                replay(z,h,d,stats)
                low,high=reader.bounds(z,h,d)
                for l in sorted({low-1,low,high-1,high}):
                    args=board(z,h,d,l)
                    upper=reader.decide(*args,fractional=True)
                    assert upper==reader.decide(*args)
                    if l>=high:
                        assert reader.verify(*args,upper)
                        stats["constructive boundary"]+=1
                        if reader.times.decide(*args) is None:stats["previously undecided"]+=1
                    elif l<max(low,(d*(3*z-4*h)+4)//5):
                        assert upper is False
                        stats["exclusion"]+=1
                    else:
                        assert upper is None
                        stats["inconclusive"]+=1
    print(dict(stats),flush=True)


def raw(stats):
    for z,h,d in [(4,1,1),(5,1,2),(7,2,1),(8,2,3),(10,3,2),(11,3,2),(12,3,1),(14,3,3),(16,5,2),(20,3,7)]:
        if gcd(z,h)>1:continue
        lo,hi=reader.bounds(z,h,d)
        args=board(z,h,d,hi)
        literal(args,stats)
        W,H,a,b,n=args
        g=17
        for flip in (False,True):
            for swap in (False,True):
                A,B=(H,W) if flip else (W,H)
                x,y=(b,a) if swap else (a,b)
                raw=(g*A+2,g*B+16,g*x,g*y,n)
                plan=reader.decide(*raw)
                assert reader.verify(*raw,plan)
                bits=reader.encode(*raw,plan)
                assert bits==str(int(flip))+str(int(swap))
                assert reader.read(*raw,bits)==plan
                for wrong in ("00","01","10","11","",bits+"0",2,True,"??",None):
                    if wrong!=bits:assert reader.read(*raw,wrong) is None
                for bad in (None,False,tuple(plan),plan._replace(a=True),plan._replace(scale=1),
                            plan._replace(transpose=0),plan._replace(method="other"),
                            tuple.__new__(reader.Plan,()),tuple.__new__(reader.Plan,(*plan,0))):
                    assert not reader.verify(*raw,bad)
                for bad in (0,-1,n+1,True,1.0):
                    try:plan.tile(bad)
                    except IndexError:pass
                    else:raise AssertionError("invalid rank")
                stats["transforms"]+=1
                if flip and swap:literal(raw,stats)
    print(dict(stats),flush=True)


def large(stats):
    rng=Random(2026)
    for power in (8,24,70):
        h=d=2**power
        z=3*h+1
        low,high=reader.bounds(z,h,d)
        assert low==high
        assert reader.decide(*board(z,h,d,low-1),fractional=True) is False
        args=board(z,h,d,high)
        A,B,a,b,n=args
        p=reader.read(*args,"00")
        assert p and reader.verify(*args,p)
        for index in (1,n//2,n,rng.randrange(1,n)):
            x,y,w,l=p.tile(index)
            assert all(type(v) is int for v in (x,y,w,l))
            assert 0<=x<x+w<=A and 0<=y<y+l<=B and {w,l}=={a,b}
            stats["large tile queries"]+=1
        stats["largest count bits"]=n.bit_length()
        stats["largest table size bits"]=(p.R*p.T).bit_length()
        print(power,n.bit_length(),(p.R*p.T).bit_length(),flush=True)


if __name__=="__main__":
    if not __debug__:raise SystemExit("Run with assertions enabled")
    stats=Counter()
    cases(stats)
    raw(stats)
    large(stats)
    print(dict(stats))
