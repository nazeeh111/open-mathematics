"""Regression and independent physical checks for inverse_intervals.py."""
from itertools import product
from random import Random
from collections import Counter
from math import gcd
import inverse_intervals as I
import signed_strip as signed
if not __debug__:raise RuntimeError('turn on assertions')
rng=Random(363)
c=Counter()

def pair(t,kind):
    f=t+3-t%2
    if kind==0:return f,f+2
    if kind==1:
        a=5*t+(1 if not t%2 else 6)
        return a,(3*a+2)//5
    if kind==2:return 2*f-2,f
    if kind==3:return f,7*f+2

def literal(B):
    n=B.n
    L=I.witness(B)
    assert n==L.n
    mask=[(1<<B.W)-1 for j in range(B.H)]
    for i in range(n):
        x,y,w,h=L.tile(i)
        assert all(type(z)is int for z in (x,y,w,h))
        assert 0<=x<=B.W-w and 0<=y<=B.H-h and {w,h}=={B.a,B.b}
        bits=((1<<w)-1)<<x
        for j in range(y,y+h):
            assert mask[j]&bits==bits,(B,I._kind(B),i,x,y,w,h)
            mask[j]^=bits
    holes=[]
    for y,row in enumerate(mask):
        while row:
            b=row&-row
            holes.append((b.bit_length()-1,y));row^=b
    assert len(holes)==B.t
    def start(v,s):return 0 if s>0 else -v
    for m,h,w,s in [(B.a,B.t,1,B.sigma),(B.b,1,B.t,-B.tau)]:
        expected={((x+start(w,s))%m,(y+start(h,s))%m)
                  for x in range(w) for y in range(h)}
        assert {(x%m,y%m) for x,y in holes}==expected
    for rank in (-1,n):
        try:L.tile(rank)
        except IndexError:pass
        else:raise AssertionError((B,rank))
    c['physical boards']+=1;c['physical tiles']+=n;c['holes']+=B.t
    if (B.t+1)*abs(B.D)>=B.b or (B.t+1)*abs(B.E)>=B.a:c['overlapping seams']+=1
    return holes

def geometry():
    once=set()
    for t in range(1,9):
        for which,flip,s,r in product(range(3),(0,1),(-1,1),(-1,1)):
            a,b=pair(t,which)
            if flip:a,b=b,a
            for p,q in [(0,0),(1,1),(1,4),(2,2),(3,3),(5,2)]:
                B=I.Board(a,b,t,p,q,s,r)
                assert B.transpose().transpose()==B
                assert B.W==B.transpose().H
                assert I.Board.from_walls(B.W,B.H,a,b)==B
                assert I.attained(B)==I.attained(B.formal())==I.attained(B.transpose())
                P=I.Pallet(B.W,B.H,B.b,B.a)
                assert P.attained==I.attained(B)
                c['ordered inputs']+=1
                kind=I._kind(B)
                if I.attained(B):
                    if B.n<2100 and (t,which,kind,s,r) not in once:
                        literal(B);once.add((t,which,kind,s,r))
                elif p and q:
                    assert P.fits(P.area-1)
                    for i in [0,P.lower-1,rng.randrange(P.lower)]:
                        x,y,w,h=P.tile(i)
                        assert 0<=x<=B.W-w and 0<=y<=B.H-h
                        c['one-below ranks']+=1
    print('physical',dict(c),flush=True)

def check_strip(B):
    assert I._kind(B)=='strip'
    L=I._Bands(B)
    full=sum(len(L.line(j)) for j,n,z,cf in L.groups)
    assert full>0 and len(L.groups)<60
    for j,n,z,cf in L.groups:
        for k in set([0,n-1,n//2,rng.randrange(n)]):
            A=L.line(j+4*k)
            C=cf[0]+cf[1]*k+cf[2]*k*(k-1)//2
            assert sum(g.count for g in A)==C,(B,j,n,k,cf,C)
            c['sampled band totals']+=1
    if B.t<=200:
        old=tuple(g for j,n,*_ in L.source.groups for k in range(n)
                  for g in L.source.grids(j+4*k))+tuple(L.source.extra)
        old=tuple(I.Grid(g.x,g.y,g.u,g.z,g.w,g.h) for g in old)
        H=I.transport(B.formal(),B,old)
        G=I.transport(B,B.formal(),H)
        assert len(G)<=len(H)<=len(old)
        c['round trips']+=1;c['source grids']+=len(old)
        c['grids removed']+=len(old)-len(H)
    for k in [0,L.core-1,L.n-1,rng.randrange(L.n)]:
        x,y,w,h=L.tile(k)
        assert {w,h}=={B.a,B.b} and 0<=x<=B.W-w and 0<=y<=B.H-h
        c['signed ranks']+=1
    c['bits']=max(c['bits'],L.n.bit_length())

def strips():
    for t in [1,2,3,4,6,7,8,10,11,13,14,16,18,26,40,61,100,101,
              121,152,168,186,200,418,675,2**75+11,2**100+12,2**350+14]:
        for s in (1,-1):
            a,b=pair(t,1)
            if s<0:a,b=b,a
            tests=[(1,signed.threshold(t))] if t%2==0 or t==1 else []
            tests.extend([(2,(t+4)//4 if t%2 else signed.seven_height(t)),
                          (signed.wide_count(t),1),(t+12,t+9)])
            for p,q in set(tests):
                B=I.Board(a,b,t,p,q,s,-s)
                check_strip(B)
    print('strips',dict(c),flush=True)

def old_signed():
    for t,p,q in product(range(1,120),range(11),range(11)):
        k=I.strip_case(p,q,t)
        fresh=k if k in (None,False) else True
        assert fresh==signed.decide(t+3-t%2,t,p,q)
        c['signed decisions']+=1

def large():
    for j in (32,128,512):
        t=2**j+4
        for s,r,x in product((-1,1),(-1,1),(0,1)):
            a,b=pair(t,2)
            if x:a,b=b,a
            h=2**(j//2)+3
            B=I.Board(a,b,t,h,h,s,r)
            assert I.attained(B)
            K=I.Pallet(3*B.H+1,3*B.W+2,3*a,3*b)
            assert K.fits(B.n) and not K.fits(B.n+1)
            for k in [0,B.n-1,*[rng.randrange(B.n) for i in range(7)]]:
                x0,y0,w,h=K.tile(k)
                assert {w,h}=={3*a,3*b}
                assert x0%3==y0%3==0 and 0<=x0<=3*B.H-w and 0<=y0<=3*B.W-h
                c['large scaled ranks']+=1

def reject():
    invalid=[(5,7,1,0,0,True,1),(5,7,1,0,0,1,1.0),(6,8,1,1,1,1,1),
             (7,9,0,1,1,1,1),(9,10,4,2,1,1,-1)]
    for x in invalid:
        try:I.Board(*x)
        except ValueError:c['rejections']+=1
        else:raise AssertionError(x)
    F=I.Board(7,9,4,1,1)
    T=I.Board(21,13,4,1,1)
    assert (T.W,T.H)==(568,571)
    A=I.Change(F,T)
    assert (A.point(50),A.point(63))==(295,273)
    for f,args in [(I.Change,(F,T.transpose())),(I.verify,(F,[])),
                   (I.Pallet,(F.W,F.H,True,9))]:
        try:f(*args)
        except ValueError:c['rejections']+=1
        else:raise AssertionError(args)

if __name__=='__main__':
    reject()
    old_signed()
    geometry()
    strips()
    large()
    print('PASS',dict(c))
