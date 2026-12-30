"""Compare arithmetic search to direct integer and geometric checks."""

from collections import Counter
from fractions import Fraction
from math import gcd
from random import Random

import offset_windows as ow
from test_offset_windows import example
from audit_residue_windows import direct
from residue_windows import verify_grids

if not __debug__:
    raise RuntimeError("run without -O")


def brute(W,H,a,b,beta,m,n):
    F=(beta+m)*b-H
    alpha=(H-beta*b)//a
    J=(beta*b-F)//a
    possible=[]
    for j in range(W//(a*b)+1):
        width=W-a*b*j
        for y in range(1,width//(2*a)+1):
            for x in range(1,(width-a*y)//b+1):
                if n==(J+alpha)*x+(m+beta)*y+j*H:
                    possible.append((x,y,j))
    return possible


def compare(t):
    rng=Random(332)
    for _ in range(6200):
        a=rng.randint(2,9)
        b=rng.randint(a+1,2*a+3)
        m=rng.randint(1,10)
        beta=rng.randint(1,6)
        alpha=m*b//a
        F=m*b-alpha*a
        if not 0<F<b:
            continue
        W=rng.randint(1,10*a*b)
        H=beta*b+alpha*a
        n=rng.randint(1,max(1,W*H//(a*b)))
        data=(W,H,a,b,beta,m,n)
        all_cases=brute(*data)
        got=ow.corners(*data)
        assert got in all_cases if all_cases else got is None, (data,all_cases,got)
        t["literal comparisons"]+=1
        t["nonempty"]+=bool(all_cases)
        t["several answers"]+=len(all_cases)>1
        t["nonzero strip"]+=got is not None and got[2]>0


def endpoint(t):
    rng=Random(3833)
    for _ in range(6500):
        k,q,tau=rng.randint(1,17),rng.randint(1,12),rng.randint(1,15)
        L=k*tau+rng.randint(1,24)
        E=rng.randint(2*tau,25*tau)
        P=E-2*tau+rng.randint(1,4*tau)
        nu=rng.randint(0,5*k)
        sigma=(nu+k-1)//k
        kink=1+Fraction(nu,sigma) if sigma else 2
        c=rng.randint(1,max(1,4*q*k*(nu+2)))
        sites=list(ow._sites(E,q,L,tau,nu,sigma))
        assert len(sites)<=6
        assert all(0<=u<=q and 2*r<=v and L*u*r+tau*v<=E*r for u,v,r in sites)
        literal=all((c-k*u*v)*(P-E+L*u+tau*v)>k*(q-u)*P*min(nu,sigma*(v-1))
                    for u in range(q+1) for v in (2,kink,Fraction(E-L*u,tau))
                    if v>=2 and L*u+tau*v<=E)
        assert ow.capacity(c,k,E,q,L,tau,P,nu)==literal
        t["endpoint comparisons"]+=1
        t["fractional breakpoints"]+=int(kink)!=kink


def windows(t):
    for a in range(4,42):
        for k in range(1,min(9,a)):
            for D in range(1,4*a):
                nu,rho=divmod(k*D,a)
                P=(a-rho)//k
                if not P:
                    continue
                sigma=(nu+k-1)//k
                for K in {1,k-1}:
                    if gcd(k,K)!=1:
                        continue
                    offsets=set()
                    for i in range(1,k+2):
                        first=(D-i*K*a//k)%a
                        actual={p for j in range(P) for p in range((first+j)%a,D,a)}
                        expected={D-r*a//k+j for j in range(P)
                                  for r in range(1,nu+1) if (r-i*K)%k==0}
                        assert actual==expected
                        offsets|=actual
                        assert len(offsets)<=P*min(nu,i*sigma)
                        t["individual windows"]+=1
                    assert len(offsets)==nu*P
                    t["saturated windows"]+=1


def boards(t):
    for d in (1,2,4):
        W,H,a,b,n=example(0,d,1)
        gs=ow.grids(W,H,a,b)
        assert verify_grids(W,H,a,b,n,gs)
        assert direct(W,H,a,b,gs)==n
        t["expanded tiles"]+=n
    for r in (1,17,2**90+1,2**307):
        W,H,a,b,n=example(r,4*(930*r+407)**2,800*(930*r+407)**3)
        p=ow.bounds(W,H,a,b)
        assert p.upper==n and p.long
        assert ow.decide(W,H,a,b,n) is True and ow.decide(W,H,a,b,n+1) is False
        assert verify_grids(W,H,a,b,n,ow.grids(W,H,a,b))
        t["large boards"]+=1
        t["largest target bits"]=max(t["largest target bits"],n.bit_length())


if __name__=="__main__":
    totals=Counter()
    compare(totals)
    endpoint(totals)
    print("Counts",dict(totals))
    windows(totals)
    boards(totals)
    print("Complete",dict(totals))
