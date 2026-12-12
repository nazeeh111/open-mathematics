"""A negative check on preserving expected Bernoulli overflow layer by layer.

The two infima are not compared by this example. It tests one possible map.
"""
from fractions import Fraction as Q
from math import comb

if not __debug__:
    raise SystemExit("enable assertions")

def overflow(n,k,p):
    return sum((j-k)*comb(n,j)*p**j*(1-p)**(n-j) for j in range(k+1,n+1))

def transport(n,k,p):
    value=overflow(n,k,p)
    lo,hi=Q(0),p
    for i in range(44):
        t=(lo+hi)/2
        if overflow(n+1,k,t)<value:
            lo=t
        else:
            hi=t
    assert overflow(n+1,k,lo)<=value<=overflow(n+1,k,hi)
    return lo,hi

def rewards(n,k,p,q,h):
    # 0, 1 and 1+h, with probabilities 1-p, p-q and q.
    assert 1>=p>=q>=0 and h>0
    V=[Q(0)]*(k+1)
    for _ in range(n):
        for j in range(k,0,-1):
            d=V[j]-V[j-1]
            V[j]+=(p-q)*max(1-d,0)+q*max(1+h-d,0)
    return V[k],n*(p+h*q)-overflow(n,k,p)-h*overflow(n,k,q)

def compare(n,k,p,q,h):
    a,b=transport(n,k,p)
    c,d=transport(n,k,q)
    assert d<a
    v,t=rewards(n,k,p,q,h)
    vlo,tlo=rewards(n+1,k,a,c,h)
    vhi,thi=rewards(n+1,k,b,d,h)
    assert vhi>=vlo and thi>=tlo
    print(k,n,'to',n+1,'in units of 1e-10')
    print('short ratio upper',-((-v/t*10**10)//1))
    print('long ratio lower',vlo/thi*10**10//1)
    print('increase lower',(vlo/thi-v/t)*10**10//1)
    print('long tail brackets',a,b,c,d)
    return vlo/thi-v/t

if __name__=='__main__':
    assert compare(32,3,Q(3,20),Q(43,2000),Q(1,7))>Q(1,10**6)
