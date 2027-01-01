"""Outward bounds on the discontinuous tree transition, plus checks directly on local input tables."""
from fractions import Fraction as F
from math import isqrt,comb
from flow_measure import run
from flow_discover import tables
import json,sys
def intv(q,d):
    return [int(q*d),-((-q*d).__floor__())] if q>=0 else [(d*q).__floor__(),-((-d*q).__floor__())]
def gate(t,z):
    m=len(t)-1
    return sum(val*comb(m,i)*z**i*(1-z)**(m-i) for i,val in enumerate(t))
def direct():
    # Finite validation uses the binomial lookup table with exact rational
    # operations. It does not call the reduction or its power coefficients.
    data=[]
    den=2**57
    for name,a,m in [('three',20,3),('six',20,6),('jump',22,3)]:
        for v in [-1,0,1]:
            N=256
            plus,minus=tables(name,1+F(v,N))
            for r,s in [(10,11),(320,347),(320,357)]:
                x=y=F(1)
                for n in range(1,5):
                    x,y=gate(plus,(x*(s+r)+y*(s-r))/(2*s)),gate(minus,(y*(s+r)+x*(s-r))/(2*s))
                    data.append(((n,m,a,v,N,r,s),x,y))
    for (args,x,y),(d,l,h,L,H) in zip(data,run([t[0] for t in data]),strict=True):
        assert d==den and l<=x*d<=h and L<=y*d<=H,(args,d,l,h,L,H,x,y)
    return len(data)
def jump():
    # Invert the stationary equation using t=1-2B*z/A. Its derivative is
    # increasing on (1/2,1). No stationary point below 1/2 can minimize.
    a,b,h=F(11,100),F(1,5),F(1,10)
    def f(t):return 2*a*a*t*t*(2*t-1)/b-h
    low,high=F(1,2),F(1)
    for _ in range(110):
        q=(low+high)/2
        if f(q)<0:low=q
        else:high=q
    assert f(low)<0<f(high) and low>F(95,100)
    def vals(t):
        z=a*(1-t)/(2*b)
        return 1-2*a*a*t*(1-t)**2/b,z,z*z+h*(1-t)/(2*b*t)
    d=10**25
    lower=vals(high);upper=vals(low)
    assert lower[0]>upper[0] and lower[1]<upper[1] and lower[2]<upper[2]
    # The emitted t interval is also independently checked by substitution.
    left=low*d//1;right=-((-high*d)//1)
    assert f(F(left,d))<0<f(F(right,d))
    return dict(den=d,t=[int(left),int(right)],
             threshold=[intv(upper[0],d)[0],intv(lower[0],d)[1]],
             mean=[isqrt((lower[2]*d*d).__floor__()),isqrt((upper[2]*d*d).__floor__())+1],
             z=[intv(lower[1],d)[0],intv(upper[1],d)[1]])
def main():
    if not __debug__:raise RuntimeError('assertions required')
    v=jump()
    assert v['threshold'][0]*10**9>v['den']*999755919
    v['direct_checks']=direct()
    print(json.dumps(v,indent=2))
if __name__=='__main__':main()
