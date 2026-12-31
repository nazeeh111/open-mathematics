"""Construct an approximate saddle point. Only checks/wave.py certifies it.

No numerical optimizer or unverified root is needed by the proof.
"""
from fractions import Fraction as Q
from math import asin, cos, pi
import json

X = Q(92367769168885,10**14)
S = 10**18


def zero(f, a, b):
    if f(a) >= 0 or f(b) <= 0:
        raise ValueError("root not bracketed")
    for _ in range(65):
        c=(a+b)/2
        if f(c)>0:
            b=c
        else:
            a=c
    return (a+b)/2


def raw(t, price):
    u = asin(t)-price
    a = (u+max(u,asin(.5-t)))/2
    b = asin(.75-t)-price
    return cos(a)+cos(b)-2*float(X)


def solve(t):
    return zero(lambda p:raw(t,p),-.05,.05)


def boundary(t):
    return asin(t)-asin(.5-t)


def make():
    h = zero(lambda t:raw(t,boundary(t)),.25,.27)
    knot = Q(round(h*10**12),10**12)
    panels = [(Q(1,4),knot,128),(knot,Q(3,8),2048)]
    profiles=[]
    for j,(a,b,n) in enumerate(panels):
        step = (b-a)/n
        profile = [round(solve(float(a+i*step))*S) for i in range(n+1)]
        profile[-1 if j==0 else 0] = round((boundary(float(knot))+(1-2*j)*1e-13)*S)
        profiles.append(profile)
    # Correct the mean slope. Keep the two one-sided values at the join.
    area=Q(0)
    free=Q(0)
    for (a,b,n),p in zip(panels,profiles):
        area+=(b-a)/n*(2*sum(p)-p[0]-p[-1])/2
        free+=(b-a)/n*Q(2*n-1,2)
    aim=round(pi*4.0771451704e-6*S/8)
    shift=round((aim-area)/free)
    for j,p in enumerate(profiles):
        for i in range(1 if j else 0,len(p) if j else len(p)-1):
            p[i]+=shift
    return {"split":str(knot),"halfwidth":str(X),"scale":S,"slopes":profiles}


if __name__=='__main__':
    print(json.dumps(make(),separators=(',',':')))
