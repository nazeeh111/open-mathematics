"""Exact comparisons for the two-product certificate. Python 3.10+."""
from collections import Counter
from dataclasses import replace
from fractions import Fraction
from itertools import product
from math import gcd
from random import Random

from round_loss import Board
from round_prices import prices, verify


def small(p, tally):
    a,b,P,q,f,s,t=p.plan
    W,H=p.W,p.plan.H
    A,B,gap=p.A,p.B,p.margin
    # Compare prefixes with a direct unrestricted maximum over all fitting pairs.
    horiz=[p._columns(i) for i in range(W+1)]
    vert=[p._rows(y) for y in range(H+1)]
    for i,values in enumerate(horiz):
        best=[0,0]
        for j in range(i//b+1):
            k=(i-j*b)//a
            best[0]=max(best[0],q*k+P*j)
            best[1]=max(best[1],q*(A+1)*k+P*A*j)
        assert values==tuple(best)
    c,e=divmod(f,s+1)
    hits=[i*(s+1)*a+j*b for i in range(c+1) for j in range(1,s+1)]
    hits.extend(f*a+j*b for j in range(s-max(e-1,0)+1,s+1))
    assert len(set(hits))==len(hits)
    for y,(r,m) in enumerate(vert):
        best=max(B*(q*i+P*j)-gap*(min(j,s) if i<=f else 0)
                 for j in range(y//b+1) for i in range((y-j*b)//a+1))
        assert m==gap*sum(z<=y for z in hits) and r==best-A*m
    for seq in horiz,vert:
        assert seq[0]==(0,0)
        assert all(v<=x and w<=y for (v,w),(x,y) in zip(seq,seq[1:]))
        tally["prefixes"]+=len(seq)
    for w,h in ((a,b),(b,a)):
        lower=[min(horiz[i+w][k]-horiz[i][k] for i in range(W+1-w))
               for k in (0,1)]
        for j in range(H-h+1):
            assert sum((vert[j+h][k]-vert[j][k])*lower[k] for k in (0,1))>=p.unit
        tally["placements"]+=(W-w+1)*(H-h+1)
    tally["queries"]+=1

def literal(args,tally):
    W,H,a,b,n=args
    p=prices(*args)
    assert verify(*args,p) and p.limit<n
    # Expand the cells once. Compare all placement constraints by inclusion-exclusion.
    accum=[[0]*(W+1) for _ in range(H+1)]
    for j in range(H):
        for i in range(W):
            z=p.box(i,j,i+1,j+1)*p.unit
            assert z.denominator==1 and z>=0
            accum[j+1][i+1]=accum[j+1][i]+accum[j][i+1]-accum[j][i]+z.numerator
    assert accum[-1][-1]==p.limit*p.unit
    for w,h in ((a,b),(b,a)):
        for j in range(H-h+1):
            for i in range(W-w+1):
                val=accum[j+h][i+w]+accum[j][i]-accum[j][i+w]-accum[j+h][i]
                assert val>=p.unit
                if not (37*i+19*j)%149:
                    assert val==p.unit*p.box(i,j,i+w,j+h)
                tally["literal placements"]+=1
    assert not verify(*args,replace(p,transpose=int(p.transpose)))
    assert not verify(*args,replace(p,scale=p.scale+1))
    assert not verify(*args,replace(p,plan=p.plan._replace(t=n+1)))
    assert not verify(*args,replace(p,plan=p.plan._replace(p=True)))
    assert not verify(*args,None)
    for bad in ((0,0,W+1,H),(1,1,0,0),(-1,0,W,H),(False,0,W,1)):
        try:
            p.box(*bad)
        except ValueError:
            pass
        else:
            raise AssertionError(bad)
    tally["literal boards"]+=1


def run():
    stats=Counter()
    for u in (2,3,10,2**1200+3):
        args=60*u+17,13*u+4,3*u+1,4*u+1,65
        p=prices(*args)
        assert verify(*args,p) and p.limit==Fraction(1819,28)
        assert prices(args[0]+1,*args[1:]) is None
    args=(56,21,5,6,39)
    x=prices(*args)
    assert x is not None and x.limit==Fraction(389,10) and verify(*args,x)
    assert not verify(*args,object.__new__(type(x)))
    assert not verify(*args,replace(x,plan=tuple.__new__(Board,())))
    assert prices(57,21,5,6,39) is None
    literal(args,stats)
    literal((137,30,7,9,65),stats)
    literal((61,275,18,14,65),stats)
    boards={}
    for f in range(2,9):
        for s in range(1,f):
            for t in range(1,11):
                for m,h in ((1,1),(2,1),(3,2),(5,2)):
                    q=(f-1)*m+h
                    P=q+m
                    for u in (1,2,3,4):
                        a=q*u//m+1
                        b=a+u
                        if gcd(a,b)!=1:
                            continue
                        z=Board(a,b,P,q,f,s,t)
                        E,D,G=z.thresholds()
                        if z.delta>z.next_price:
                            continue
                        for shift in {0,min(E*z.delta,z.next_price)-1,min(z.next_price,D*z.delta)-1}:
                            args=(z.W0+shift,z.H,a,b,z.N)
                            cert=prices(*args)
                            assert cert and verify(*args,cert)
                            assert cert.limit<z.N
                            stats["boards"]+=1
                            if E*z.delta>z.next_price:
                                stats["beyond degree guard"]+=1
                            if cert.margin>1:
                                stats["larger margin"]+=1
                            key=(m,min(1,shift),s,f)
                            if key not in boards or args[0]<boards[key][0]:
                                boards[key]=args

    for args in boards.values():
        small(prices(*args),stats)
    assert stats['larger margin']>0
    # Additional slack, transposition, and the original common factor.
    random=Random(137)
    for args in random.sample(list(boards.values()),24):
        W,H,a,b,n=args
        H+=min(b-a,a-(H%a))-1
        for g in (1,5):
            x,y=g*W+g-1,g*H+g-1
            p=prices(y,x,b*g,a*g,n)
            assert p and verify(y,x,b*g,a*g,n,p)
            for w,h in ((a*g,b*g),(b*g,a*g)):
                for i,j in product([0,y-w,random.randrange(y-w+1)],[0,x-h,random.randrange(x-h+1)]):
                    assert p.box(i,j,i+w,j+h)>=1
                    stats["rescaled placements"]+=1
    for j in (1,2**256+3,2**1024+5):
        s,c=2*j+3,j+1
        q=(c-1)*(s+1)+1
        u=(c*(s+1)+1)*j
        z=Board(q*u+1,(q+1)*u+1,q+1,q,q,s,c*u)
        W=z.W0+u-j
        args=(W,z.H,z.a,z.b,z.N)
        p=prices(*args)
        assert p and verify(*args,p)
        for i in (0,W//2,W-z.a):
            y=z.H-z.b
            assert p.box(i,y,i+z.a,z.H)>=1
            stats["indexed placements"]+=1
        stats["largest target bits"]=z.N.bit_length()
    print(dict(stats))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit('Use Python assertions.')
    run()
