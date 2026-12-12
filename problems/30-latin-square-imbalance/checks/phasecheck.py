"""Exact identities and finite Fourier tests for the mixed-shift rigidity proof."""
from cmath import exp
from fractions import Fraction
from math import pi
from collections import Counter
from mixed import prime, orders


def scalar():
    # The polynomial and its derivative at the point of tangency.
    x=Fraction(14,25)
    s=x-x**3/6
    ds=1-x*x/2
    L=Fraction(822,1000)+2*x/21+x*x/4-5*x**3/18
    dL=Fraction(2,21)+x/2-5*x*x/6
    v=Fraction(25,9)*Fraction(645,1000)
    Q=L*L-v*(11*x/7-x*x/2-s*s)
    dQ=2*L*dL-v*(Fraction(11,7)-x-2*s*ds)
    lo=-2*Fraction(104,100)*Fraction(3,4)+v*(1+2*(1-Fraction(9,32))**2-2*Fraction(9,16))
    assert lo==Fraction(6881,102400)>0
    assert Q>Fraction(27,1000) and abs(dQ)<Fraction(3,1000)
    assert min(Q-x*dQ,Q+(Fraction(3,4)-x)*dQ)>0
    print("The tangent and second derivative bounds passed in rational arithmetic.")


def characters(p):
    G=range(1,p)
    g=next(t for t in G if len({pow(t,i,p) for i in G})==p-1)
    log={pow(g,i,p):i for i in range(p-1)}
    for a in (-1,1):
        for b in (-1,1):
            values=[(1+a*c)*(1+b*pow(c,-1,p))%p for c in range(2,p-1)]
            assert not values or min(values)>0
            for j in range(1,p-1):
                S=sum(exp(2j*pi*(j*log[y]%(p-1))/(p-1)) for y in values)
                assert abs(S)<=2*p**0.5+1+1e-9
                if a!=b and j%2:
                    assert abs(S)<1e-9


def profiles(p):
    G=range(1,p)
    n=p-1
    W=list(orders(p))
    args=[0]+[v for i in range(1,(p+1)//2) for v in (p-i,i)]
    # Both exponents, nonconstant shifts, slopes with and without repeats.
    params=[(u, (3*u+u*u)%p, 1 if u%3 else -1) for u in G]
    params.extend([(1,0,1),(p-1,p-1,-1)])
    assert set(u for u,b,e in params)==set(G)
    N=4*p
    def h(z):
        u=z%N
        return u*(N-u)
    def tau(z):
        return 2*min(z%N,(-z)%N)
    def phase(s,r):
        u,b,e=params[s]
        return 4*u*pow(r,e,p)+4*args[b]+1
    for s,(u,b,e) in enumerate(params):
        for r in G:
            y=tau(phase(s,r))
            mark=y>2*(2*b+1)
            assert y==4*W[b][u*pow(r,e,p)%p]+2+4*mark
            for t in G:
                a,c=phase(s,r),phase(s,t)
                assert N*abs(y-tau(c)) == 2*h(a-c)+2*h(a+c)-h(2*a)-h(2*c)

    for a in (-1,1):
        for b in (-1,1):
            freq=Counter()
            for r in G:
                for t in G:
                    if r==t or r+t==p:
                        continue
                    v=(r+a*t)%p
                    z=(pow(r,-1,p)+b*pow(t,-1,p))%p
                    c=t*pow(r,-1,p)%p
                    assert v*z%p == (1+a*c)*(1+b*pow(c,-1,p))%p
                    freq[v,c]+=1
            assert len(freq)==(p-1)*(p-3) and all(x==1 for x in freq.values())

    # Parseval with the zero argument removed.
    def root(t):
        return exp(2j*pi*(t%N)/N)
    for l in (1,2):
        V=[sum(root(l*(4*u*r+4*args[b]+1)).real for u,b,e in params) for r in range(p)]
        U=[sum(root(l*(1 if u==t else -1)*(4*args[b]+1))
               for u,b,e in params if u in {t,p-t}) for t in G]
        for t in G:
            value=sum(V[r]*root(-4*l*r*t) for r in range(p))
            assert abs(2*value/p-U[t-1])<1e-10
        avg=sum(U)/n
        mean=sum(V[1:])/n
        assert abs(sum(abs(z-avg)**2 for z in U)-
                   4*sum((z-mean)**2 for z in V[1:])/p)<1e-9
    return len(params)*n*n


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    scalar()
    total=0
    for p in range(3,60,2):
        if prime(p):
            if p>3:
                characters(p)
            total+=profiles(p)
    print("Character sums, Parseval and",total,"individual folded differences passed.")
