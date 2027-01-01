"""Tests requiring no expansion of input lengths. Only the companion files
are used when a layout is actually indexed. Run with assertions enabled."""
import inverse_intervals as I
import below_area
from collections import Counter
from itertools import product
from random import Random
from math import gcd
if not __debug__:raise RuntimeError('Enable assertions')
R=Random(403)
S=Counter()

def branch(B):
    k=I._kind(B)
    return branch(B.transpose()) if k=='transpose' else k

def yes_bounds():
    for p,q in product(range(2,25),repeat=2):
        for e in (0,1):
            test=I.ceiling(p,q,e)
            old=2*I._limit(p+1-e,q+1-e,e)+e
            assert test<=old and test%2==e
            for t in [test+2,test,test-2]:
                m=t+3-e
                B=I.Board(m+2,m,t,p,q)
                if t>test:assert I.attained(B) is False
                else:assert I.attained(B) is not False
            if old>test:
                B=I.Board(test+5-e+2,test+5-e,test+2,p,q)
                assert B.t<=old and I.attained(B) is False
                S['new exclusions']+=1
                if p==q or (p*q)%29==3:
                    A=I.Pallet(B.W,B.H,B.a,B.b)
                    assert not A.fits(B.n) and A.fits(B.n-1)
                    C=below_area.certificate(B.W,B.H,B.a,B.b)
                    assert below_area.verify(B.W,B.H,B.a,B.b,B.n-1,C)
                    for z in [0,A.lower//2,A.lower-1]:
                        a,b,u,v=A.tile(z)
                        assert 0<=a<=B.W-u and 0<=b<=B.H-v and {u,v}=={B.a,B.b}
                    S['nine-grid certificates']+=1
            S['paired limits']+=1
            assert branch(I.Board(2*q+7,2*q+5,2*q-2,2,q))
            assert branch(I.Board(2*q+7,2*q+5,2*q-3,2,q))
            assert branch(I.Board(4*q+7,4*q+5,4*q-5,3,q))
            T=max(2,6*q-10-2*(q%2==0))
            assert branch(I.Board(T+5,T+3,T,3,q))
    print('threshold',dict(S),flush=True)

def transitions():
    for t in range(2,18):
        a=t+3-t%2
        for p,q in product(range(2,8),repeat=2):
            B=I.Board(a+2,a,t,p,q)
            if I.attained(B):
                k=branch(B)
                S[k]+=1
                if S[k]<4:
                    plan=I.witness(B)
                    for n in (0,B.n//2,B.n-1):
                        x,y,w,h=plan.tile(n)
                        assert {w,h}=={a,a+2} and 0<=x<=B.W-w and 0<=y<=B.H-h

def targets():
    for exponent in [45,113,513]:
        for e in (0,1):
            t=2**exponent+e
            a,b=5*t+1+5*e,3*t+1+3*e
            for sign in (1,-1):
                x,y=(a,b) if sign>0 else (b,a)
                for p,q in [(2,t),(t,2),(3,t//3+9),(t//3+9,3)]:
                    B=I.Board(x,y,t,p,q,1,1) if sign<0 else I.Board(x,y,t,q,p,-1,-1)
                    assert I.attained(B),(B,branch(B))
                    L=I.witness(B)
                    assert B.n==L.n
                    for k in (0,B.n-1,R.randrange(B.n)):
                        j,i,w,h=L.tile(k)
                        assert 0<=j<=B.W-w and 0<=i<=B.H-h and {w,h}=={x,y}
                        S['very large frame ranks']+=1

if __name__=='__main__':
    yes_bounds();transitions();targets()
    print('PASS',dict(S))
