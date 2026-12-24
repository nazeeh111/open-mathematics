"""Replay midpoint pairs and bound both algorithms' worst normalized errors."""
from fractions import Fraction as F
from math import isqrt
import json
from pathlib import Path
import sys
from verify import check,dot,verify,vector,scalar


def measure(cert):
    data=cert['observation']
    x=data['rows']
    n=len(x);m=len(x[0])
    p=data['pair']
    u,v=vector(p['u'],m),vector(p['v'],m)
    basis=p['basis']
    check(type(basis) is list and len(basis)==m and sorted(set(basis))==basis and
          all(type(j) is int and 0<=j<n for j in basis),'basis')
    w2=scalar(data['lower_squared'])
    y=vector(data['data'],n)
    check(all(y[i]==abs(dot(row,v if i in basis else u)) for i,row in enumerate(x)),
          'wrong amplitudes')
    check(all((abs(dot(r,v))>abs(dot(r,u)) if i in basis else dot(r,v)==0)
              for i,r in enumerate(x)),'pair conditions')
    noise=sum(dot(x[i],u)**2/dot(x[i],x[i]) for i in basis)
    check(0<dot(u,u)<=dot(v,v) and w2*dot(u,u)<=noise,'separation')
    est=vector(cert['estimate'],m); fit=vector(cert['least_squares'],m)
    def error(s,z):
        return min(sum((b-sign*t)**2 for b,t in zip(s,z,strict=True)) for sign in (-1,1))
    signals=[[a+sign*b for a,b in zip(v,u,strict=True)] for sign in (-1,1)]
    for s in signals:
        check(sum((abs(dot(r,s))-t)**2/dot(r,r) for r,t in zip(x,y,strict=True))==noise,
              'different disturbance')
        check((3 if m%2==0 else F(5,2))*noise<w2*dot(s,s),'outside sharp regime')
    ratios=[max(error(s,z) for s in signals)*w2/noise for z in (est,fit)]
    check(ratios[0]<=1,'decoder failed')
    return ratios


def scaled_sqrt(q,places=6):
    return isqrt(q.numerator*10**(2*places)//q.denominator)


def replay(cert):
    result=verify(cert)
    x,y=measure(cert)
    return result+' | floor(10^6 times worst w*error/noise) '+str((scaled_sqrt(x),scaled_sqrt(y)))


if __name__=='__main__':
    if len(sys.argv)<2:
        raise SystemExit('usage: python compare.py pair-*.json')
    for f in sys.argv[1:]:
        print(f,replay(json.loads(Path(f).read_text())),flush=True)
