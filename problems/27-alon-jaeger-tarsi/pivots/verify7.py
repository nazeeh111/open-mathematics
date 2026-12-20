"""Verify a dual certificate for the list-avoidance calculation.
All arithmetic is over the integers. No optimization package is needed.
"""
from functools import lru_cache
from math import comb
from pathlib import Path
import json
import sys


def ensure(cond, message):
    if not cond:
        raise ArithmeticError(message)


def classes(s,t):
    for i in range(s+1):
        for j in range(t+1):
            for a in range(j+1):
                b = j-a
                if a >= b:
                    yield i,a,b,0
                yield i,a,b,1


def possible(s,t,r):
    # In rank r any r+1 columns support a nonzero dependence and
    # any r+2 columns support a pencil, if that many columns exist.
    x = [1]*s + [2]*t
    if len(x) > r and sum(x[:r+1]) < 8:
        return False
    if len(x) > r+1 and sum(x[:r+2]) < 12:
        return False
    return True


def source(s,t,i,a,b,z):
    j = a+b
    if i+j == 0:
        return z == 0
    if i+j < 3 or not possible(s-i,t-j,6):
        return False
    if s == 5:
        if i == 0 and j != 10:
            return False
        if i == 1 and j <= 2:
            return False
    return True


# A circular character value is a vector of its integer coefficients
# at 1, w, ..., w^4 for w a primitive fifth root of unity.
@lru_cache(None)
def polynomial(t,a,b):
    p = {(0,0): [1,0,0,0,0]}
    for y in [1]*a+[2]*b+[0]*(t-a-b):
        q = {}
        for (r,h),w in p.items():
            for x in (0,1,-1,2,-2):
                target = q.setdefault((r+(abs(x)==1),h+(abs(x)==2)),[0]*5)
                for j,v in enumerate(w):
                    target[(j+x*y)%5] += v
        p = q
    return p


@lru_cache(None)
def kraw(s,x,i):
    return sum((-1)**r * 4**(x-r) * comb(i,r) * comb(s-i,x-r)
               for r in range(x+1))


@lru_cache(None)
def circle(t,p,q,r,a,b,z):
    freq = polynomial(t,a,b)
    v = [0]*5
    if r == 0:
        rows = [(p,q,0)]
        if p != q:
            rows.append((q,p,0))
    else:
        rows = [(p,q,1),(p,q,-1),(q,p,2),(q,p,-2)]
    for c,d,h in rows:
        for j,x in enumerate(freq[c,d]):
            v[(j+h*z)%5] += x
    ensure(len(set(v[1:]))==1, "nonrational orbit sum")
    return v[0]-v[1]


def transform(s,t,row,col):
    x,p,q,r = row
    i,a,b,z = col
    return kraw(s,x,i)*circle(t,p,q,r,a,b,z)


def binom(x,y):
    return 0 if y < 0 else comb(x,y)


def inequality(s,t,key):
    if key == ('pair',):
        return (12 if s == 6 else 16), lambda i,j,z: int(i==2 and j<=2)
    if key == ('triplezero',):
        return (8 if s == 6 else 4), lambda i,j,z: int(i==3 and j==z==0)
    if key == ('repeated',) and s==5:
        return 40, lambda i,j,z: max(0,6-j) if i==1 else 0
    x,y,r = key
    ensure(0<=x<=s and 0<=y<=t and 0<=r<7, "subset indices")
    ensure(r>=x+y-2 or not possible(s-x,t-y,6-r), "invalid rank bound")
    return 5**r*comb(s,x)*comb(t,y), lambda i,j,z: binom(s-i,x-i)*binom(t-j,y-j)


def verify(path):
    data=json.loads(Path(path).read_text())
    s,t=data['singles'],data['doubles']
    ensure((s,t) in ((6,10),(5,12)), "unexpected problem")
    labels=list(classes(s,t))
    base=(0,0,0,0)
    factor=data['scale']
    ensure(type(factor) is int and factor>0, "bad scale")
    multipliers={}
    for p,y in data['primal']:
        i,a,b,z=k=tuple(p)
        ensure(k in labels and type(y) is int, "bad transform term")
        ensure(y>=0 or (z==0 and 0<i+2*(a+b)<8), "wrong sign")
        multipliers[k]=multipliers.get(k,0)-y
    for a in range(t+1):
        k=(s,a,0,1)
        multipliers[k]=multipliers.get(k,0)+factor
    upper=[]
    cost=0
    for p,y in data['bounds']:
        limit,func=inequality(s,t,tuple(p))
        ensure(type(y) is int and y>=0, "wrong bound sign")
        upper.append((func,y))
        cost+=limit*y
    residuals={}
    for col in labels:
        if not source(s,t,*col):
            continue
        i,a,b,z=col
        residuals[col]=sum(y*transform(s,t,k,col) for k,y in multipliers.items()) + sum(
            y*func(i,a+b,z) for func,y in upper)
    zero=residuals.pop(base)
    least=min(residuals.values())
    lower=zero+(5**7-1)*least-cost
    ensure(lower==data['lower'] and lower>0, (path,lower))
    print("weights",s,t,"orbits",len(labels),"admissible",1+len(residuals),
          "terms",len(data['primal']),len(upper),"positive numerator",lower)
    return lower


if __name__=="__main__":
    for f in sys.argv[1:] or ("six.json","five.json"):
        verify(f)
