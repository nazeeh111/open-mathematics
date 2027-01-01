"""Rigorous dyadic-like fixed-point enclosures for the two walk statistics and
both proxy roots and the full finite-size root. Pure Python, no libm for proofs.
"""
from math import factorial,isqrt,prod
from fractions import Fraction as F
from decimal import Decimal
from collections import Counter
import itertools,csv,sys
from functools import lru_cache

Q=10**32
def up(n,d):return -(-n//d)
def floor(x):return x.numerator//x.denominator
def ceil(x):return up(x.numerator,x.denominator)
def midpoint(s):return floor(F(s)*Q+F(1,2))
def rootint(lo,hi):
    return isqrt(lo*Q),isqrt(hi*Q)+1
def atan_inv(d):
    y=sum(F((-1)**k,(2*k+1)*d**(2*k+1)) for k in range(32))
    return y,y+F(1,65*d**65)
def pi_bound():
    a,b=atan_inv(5);c,d=atan_inv(239)
    return floor((16*a-4*d)*Q),ceil((16*b-4*c)*Q)
PI=pi_bound()
def logpart(n,d):
    r=F(n-d,n+d);assert 0<=r<=F(1,3)
    v=2*sum(r**(2*k+1)/(2*k+1) for k in range(40))
    return floor(Q*v),ceil(Q*(v+2*r**81/(81*(1-r*r))))
def scale(d,L):
    if d==3:return (L*L*Q,)*2
    if d==5:t=(Q*L,)*2
    if d==4:
        e=L.bit_length()-1
        t=tuple(a*e+b for a,b in zip(logpart(2,1),logpart(L,1<<e)))
    return tuple(y*L*L for y in rootint(*t))
@lru_cache(None)
def symbol(j,L):
    # 2 - 2 cos(2*pi*j/L) in [0,4], enclosing each Taylor term.
    x,y=(2*j*PI[0]//L,up(2*j*PI[1],L))
    a=x*x//Q;b=up(y*y,Q)
    p=q=Q
    lo=hi=0
    for k in range(1,34):
        w=2*k*(2*k-1)
        p=(p*a)//(w*Q);q=up(q*b,w*Q)
        if k<=32:
            if k%2:lo+=2*p;hi+=2*q
            else:lo-=2*q;hi-=2*p
        else:hi+=2*q
    return max(0,lo),min(4*Q,hi)
def spectrum(d,L,m,cut):
    s,t=scale(d,L)
    N=L**d
    wl=wh=hl=hh=0
    modes=[];freq=Counter()
    for p in itertools.combinations_with_replacement(range(L//2+1),d):
        if not p[-1]:continue
        k=factorial(d)//prod(factorial(c) for c in Counter(p).values())
        k*=2**sum(0<2*i<L for i in p)
        bounds=list(zip(*(symbol(j,L) for j in p)))
        X,Y=bounds
        a,b=sum(X),sum(Y)
        if m=='B':
            a-=up(sum(y*y for y in Y),8*Q)
            b-=sum(x*x for x in X)//(8*Q)
        elif m=='C':
            a-=up(sum(y*z for y,z in itertools.combinations(Y,2)),4*(d-1)*Q)
            b-=sum(x*z for x,z in itertools.combinations(X,2))//(4*(d-1)*Q)
        else:assert m=='A'
        assert 0<a<=b
        wl+=k*Q*Q//b;wh+=up(k*Q*Q,a)
        u,v=a*s//Q,up(b*t,Q)
        hl+=k*Q**3//(v*v);hh+=up(k*Q**3,u*u)
        modes.append((u,v,k*Q**2))
        if p[-1]<=cut:freq[sum(i*i for i in p)]+=k
    assert sum(m[2] for m in modes)==(N-1)*Q**2
    low=4*PI[0]**2*s;high=4*PI[1]**2*t;delta=Q*Q*L*L
    band=[(low*i//delta,up(high*i,delta),j*Q**2) for i,j in freq.items()]
    return (wl//N,up(wh,N)),(hl,hh),modes,band
def equation(Z,a,b,H,terms,which,sign):
    # sign = -1 produces a lower bound, +1 an upper bound.
    base=Q**2//Z+b*b*Q**3//(Z*Z)-a
    if sign>0:base+=2
    if which=='z':
        if sign<0:return base-sum(c*Z//(u*(u+Z))+1 for u,v,c in terms)
        return base-sum(c*Z//(v*(v+Z)) for u,v,c in terms)
    if sign<0:base-=up(H[1]*Z,Q)
    else:base-=H[0]*Z//Q
    if which=='leading':return base
    if sign<0:return base+sum(c*Z**2//(v*v*(v+Z)) for u,v,c in terms)
    return base+sum(c*Z**2//(u*u*(u+Z))+1 for u,v,c in terms)
def key(r):return int(r['d']),int(r['L']),r['rule'],F(r['a']).limit_denominator(100),int(r['b'])
def allrows():
    data={key(r):r for r in csv.DictReader(open('results/sphere.csv'))}
    assert len(data)==276
    old=None
    for pred in csv.DictReader(open('results/sphere_forecasts.csv')):
        d,L,m,a,b=key(pred);raw=data[key(pred)]
        if old!=(d,L,m):
            W,H,modes,band=spectrum(d,L,m,int(pred['cutoff']))
            old=d,L,m
        assert (Q*a).denominator==1
        # W is printed in shortest decimal form. Include one additional float ulp.
        e=max(abs(w-midpoint(pred['W'])) for w in W)+Q//10**16
        g=up(e*(L**d)*Q,scale(d,L)[0])
        assert g<Q//10**11
        assert max(abs(h-midpoint(pred['H'])) for h in H)<Q//10**14
        cert={}
        for which in ('z','leading','forecast'):
            center=midpoint(raw['z'] if which=='z' else pred[which])
            tol=Q//10**9
            terms=modes if which=='z' else band
            Lhs=equation(center-tol,int(Q*a),b,H,terms,which,-1)
            Rhs=equation(center+tol,int(Q*a),b,H,terms,which,1)
            # For the measured z allow both the ideal and supplied-temperature convention.
            assert min(Lhs,-Rhs)>(g if which=='z' else 0),(key(pred),which,Lhs,Rhs,g)
            cert[which+'_lower']=center-tol
            cert[which+'_upper']=center+tol
        assert cert['z_lower']>cert['forecast_upper']>cert['forecast_lower']>cert['leading_upper']
        yield dict(d=d,L=L,rule=m,a=str(a),b=b,den=Q,W_lower=W[0],W_upper=W[1],H_lower=H[0],H_upper=H[1],**cert)
if __name__=='__main__':
    out=None
    for k,row in enumerate(allrows()):
        if out is None:
            out=csv.DictWriter(sys.stdout,fieldnames=list(row),lineterminator='\n');out.writeheader()
        out.writerow(row)
        if k%4==3:sys.stdout.flush()
    assert k==275
