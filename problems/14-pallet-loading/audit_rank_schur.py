"""Exact supplementary checks of the two-product lower bound.

The tested vectors are formal values of the aggregate excesses. They need
not arise from any board. Tests of the Schur estimates are restricted to
nonnegative projected long-block costs, as in the proof.
"""
from fractions import Fraction as Q
from collections import Counter
from itertools import product
from random import Random
from math import gcd

stats = Counter()
gen = Random(19751)


def ratios(a,b,K,L):
    """Check the odds without division, including highly unequal remainders."""
    d = a//gcd(a,b)
    assert K>=d and L>=d
    r,s = K%d,L%d
    if not r*s:
        stats['grid cases'] += 1
        return
    w,z = K*b%a,L*b%a
    up = w+z>a
    T,U = (K-r)*b//a,(L-s)*b//a
    M,N = (r*b+(a-1 if up else 0))//a,(s*b+(a-1 if up else 0))//a
    assert (r*b-a*M)*(s*b-a*N)==min(w*z,(a-w)*(a-z))
    assert K>2*r and L>2*s
    assert 0<=M<=T and 0<=N<=U
    if M==T or N==U:
        stats['full endpoint cases'] += 1
        return
    if not M*N:
        stats['empty endpoint cases'] += 1
    assert (T*U-M*(U-N))*a*a>=r*s*b*b
    assert (T*U-N*(T-M))*a*a>=r*s*b*b
    if 3*r>K or 3*s>L:
        stats['new 2r<K<3r on at least one axis'] += 1
    if M*2>T or N*2>U:
        stats['majority of short intervals used'] += 1
    stats['ceil cases' if up else 'floor cases'] += 1


def axis(a,b,K,above):
    r = K%(a//gcd(a,b))
    h = Q(K-2*r,2*r)
    T = (K-r)*b//a
    L = (r*b+(a-1 if above else 0))//a
    rho = Q(L,T)
    return r,h,h+1,2*h+1,rho,1-rho,(Q(L,T-L) if L<T else None),Q(a*L-r*b,r*b)


def scalar(a,b,K,L,zero=False):
    W,H = K*b,L*b
    above = W%a+H%a>a
    r,h,m1,p,r1,f1,x,e1 = axis(a,b,K,above)
    s,g,m2,q,r2,f2,y,e2 = axis(a,b,L,above)
    F = (p*q-1)/2
    scale = min(W%a*(H%a),(a-W%a)*(a-H%a))
    threshold = Q(scale,4*r*s*a*b)
    assert e1*e2*b/a==4*threshold
    delta = threshold*(1+Q(1,37))
    w = Q(0) if zero else delta*gen.choice([Q(1,99),Q(1,10),1,11])
    u0 = w*Q(gen.randrange(9),8)
    v0 = w*Q(gen.randrange(9),8)
    u1 = (w-u0)/2
    v1 = (w-v0)/2
    u,v = u0+u1,v0+v1
    m = m1*m2*b/a-delta
    A = (m1*u+p*delta)/h
    B = (m2*v+q*delta)/g
    C = (p*q*delta+m1*m2*u0+p*m2*v-m1*u)/(h*g)
    budget = F*w+q*m1*u0+p*m2*v0
    assert h*g*C == p*q*delta+m1*m2*v0+q*m1*u-m2*v
    assert h*g*C == p*q*delta+budget/2
    assert C>=A+B>0
    # Compute bilinear expressions from pairs written as coefficients of g,z.
    def pair(X,Y):
        l,k = X
        a,b = Y
        return m*l*a-B*l*b-A*k*a-C*k*b
    U,V,P = (1/m1,h/m1),(1/m1,-1/m1),(p/m1,-h/m1)
    Z,T,S = (1/m2,g/m2),(1/m2,-1/m2),(q/m2,-g/m2)
    assert pair(P,Z)-p*b/a==u0 and g*(pair(P,T)-p*b/a)==u1
    assert pair(U,S)-q*b/a==v0 and h*(pair(V,S)-q*b/a)==v1
    assert pair(P,S)-p*q*b/a==w
    D1,D2 = (e1/m1,-h*(1+r1)/m1),(e2/m2,-g*(1+r2)/m2)
    D0 = pair(D1,D2)
    assert D0 == e1*e2*b/a-4*delta-(1+r1)*f2*u-f1*(1+r2)*v-(1+r1)*(1+r2)*(u0+v0)/2
    if not f1*f2:
        if not f1:assert D0 + 2*f2*v1 < 0
        if not f2:assert D0 + 2*f1*u1 < 0
        stats['endpoint projections']+=1
        return
    assert x/F<=2+2*y*(1+x) and y/F<=2+2*x*(1+y)
    E = D0/(f1*f2)
    assert E == (e1*e2*b/a-4*delta)/(f1*f2)-(1+2*x)*u-(1+2*y)*v-(1+2*x)*(1+2*y)*(u0+v0)/2
    stats['projection identities'] += 1
    den = m*C+A*B
    uu,uv,vu,vv = pair(U,Z),pair(U,T),pair(V,Z),pair(V,T)
    if min(uu,uv,vu,vv)<0:
        stats['long vectors already contradictory'] += 1
        return
    M = (-vv,uv/h,vu/g,-uu/(h*g))
    M = tuple(z*m1*m2/den for z in M)
    if not w:
        assert E<0
        stats['zero excess'] += 1
        return
    assert all(abs(z)*budget<=2*k for z,k in zip(M,(h*g,m2,m1,1)))
    for X0,X1,Y0,Y1 in product((-x*u0,u0),(-x*u1,u1),(-y*v0,v0),(-y*v1,v1)):
        D_X,D_Y = 2*y*(u1-X1),2*x*(v1-Y1)
        cross = -X0+2*y*X1-Y0+2*x*Y1
        lower = w+D_X+D_Y+(1+x)*(1+2*y)*u0+(1+y)*(1+2*x)*v0
        assert E+cross+lower<0
        X,Z = X0+X1,X0-X1/g
        Y,T = Y0+Y1,Y0-Y1/h
        schur = (C*X*Y-B*X*T-A*Z*Y-m*Z*T)/den
        parts = tuple(z*k for z,k in zip(M,(X0*Y0,X0*Y1,X1*Y0,X1*Y1)))
        assert sum(parts)==schur
        assert parts[0]<=max(x,y)*u0
        assert parts[1]*budget<=m2*u0*(w+D_Y)
        assert parts[2]*budget<=m1*v0*(w+D_X)
        assert parts[3]*budget<=F*w*(w+D_X+D_Y)
        assert schur<=lower and schur+cross+E<0
        stats['residual corners'] += 1


def main():
    for a in range(2,15):
        for b in range(1,2*a+2):
            d = a//gcd(a,b)
            for K,L in product(range(d,3*d),repeat=2):
                ratios(a,b,K,L)
    for a,b in ((5,1),(9,2),(11,3),(9,4),(22,12),(2**513+3,2),(2,3),(3,5),(4,5),(7,10),(9,10),(12,22),(13,41),(127,128),
                (2**129+7,2**129+11),(2**513,2**513+1)):
        d = a//gcd(a,b)
        for K,L in ((2*d-1,2*d-1),(2*d-1,10*d+1),(d+1,d+1),(d+1,2*d-1)):
            ratios(a,b,K,L)
            for zero in (True,False):
                scalar(a,b,K,L,zero)
    for _ in range(128):
        a = gen.randrange(2,27)
        b = gen.randrange(1,a) if _%2==0 else gen.randrange(a+1,2*a)
        d = a//gcd(a,b)
        K,L = (gen.randrange(1,9)*d+gen.randrange(1,d) for _ in range(2))
        scalar(a,b,K,L)
    for name,n in sorted(stats.items()):
        print(name,n)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    main()
