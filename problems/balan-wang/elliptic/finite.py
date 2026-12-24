"""Outward enclosures for the unit-row Sobolev design in elliptic.tex.

This program uses the integer arithmetic of rate.py. It can also transfer a
certified score of rational directions (design/certify.py) to the exact
transcendental matrix by a perturbation estimate.
"""
import argparse
from functools import lru_cache
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
from rate import D, I, PI, q, require, error, exp, sinecos


ASPECT=F('0.8314147636073805')


def sqrt(x):
    x=q(x)
    require(x.a>=0,'negative lower endpoint in square root')
    a=isqrt(D*x.a)
    b=isqrt(D*x.b)
    return I(a,b+int(b*b!=D*x.b))


@lru_cache(maxsize=16384)
def phase(v):
    """exp(2 pi i v), reducing the rational angle before applying Taylor."""
    v=F(v)%1
    h=int(4*v)
    s,c=sinecos(2*PI*(v-F(h,4)))
    return [(c,s),(-s,c),(-c,-s),(s,-c)][h]


@lru_cache(maxsize=16384)
def gaussian(v):
    """exp(-pi v) for v >= 0, with repeated squaring."""
    require(v>=0,'exponent')
    if v>=60:
        return I(0,1)  # pi v > 180 > 55 log(10)
    if v>1:
        a=gaussian(v/2)
        return a*a
    return exp(-PI*v)


def raw(m,t=ASPECT):
    """Enclose the real evaluation matrix on both complete circles."""
    require(type(m) is int and 2<=m<=128 and type(t) is F and F(1,20)<=t<=10,
            'use integer 2 <= m <= 128 and rational 0.05 <= t <= 10')
    shift=F(1,2)+F(1,2*m*m)
    cols=[]
    for label in range(m%2,m+1,2):
        h=F(label,2*m)
        d=min(h,F(1,2)-h)
        re=[]
        im=[]
        energy=q(0)
        for a in (h,h+F(1,2)):
            a-=round(a)
            # For |k| >= 25, squared frequency minus d^2 >= |k|(|k|-1).
            # Each half-tail starts below exp(-180), with ratio <= exp(-15).
            # In the norm series one of the two Gaussian factors absorbs
            # 1+4 pi^2 m (k+a)^2 <= 1+5120(|k|+1)^2 on the entire tail.
            x=y=error(F(1,D))
            energy+=error(F(1,D))
            for k in range(-24,25):
                v=k+a
                w=gaussian(m*t*(v*v-d*d))
                c,s=phase(-m*v*shift)
                x+=w*c
                y+=w*s
                energy+=w*w*(1+4*PI*PI*m*v*v)
            for u in range(m):
                c,s=phase(a*u)
                re.append(c*x-s*y)
                im.append(c*y+s*x)
        scale=sqrt(q(1 if label in (0,m) else 2)/(sqrt(m)*energy))
        cols.append([x*scale for x in re])
        if label not in (0,m):
            cols.append([x*scale for x in im])
    require(len(cols)==m,'column count')
    return [list(row) for row in zip(*cols,strict=True)]


def normalized(values):
    out=[]
    for row in values:
        # Squaring an interval containing zero may give a negative lower
        # bound. The sum over a nonzero row is still strictly positive.
        r=sqrt(sum(x*x for x in row))
        out.append([x/r for x in row])
    return out


def rounded(rows,places=20):
    require(type(places) is int and 1<=places<=50,'decimal precision')
    return [[((x.a+x.b)*10**places+D)//(2*D) for x in row] for row in rows]


def transfer(record):
    """Return a proven open bracket of denominator 10^12 for the exact frame."""
    import sys
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'design'))
    from certify import verify
    verify(record)
    require(record['aspect']==str(ASPECT),'aspect ratio')
    m=len(record['rows'][0])
    exact=normalized(raw(m)[:-1])
    data=normalized([[q(a) for a in row] for row in record['rows']])
    e=max(max(abs(z.a),abs(z.b)) for v,w in zip(exact,data,strict=True)
          for z in (x-y for x,y in zip(v,w,strict=True)))
    eps=F(m*e,D)  # the Frobenius error on any m by m block
    den=10**12
    u=F(record['lo'],record['den'])-eps
    v=F(record['hi'],record['den'])+eps
    lo=(u*den)//1
    hi=(v*den)//1+1
    require(0<lo<hi<=lo+2,'unresolved exact matrix bracket')
    return m,lo,hi,den


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('records',type=Path,nargs='+')
    for path in p.parse_args().records:
        m,lo,hi,d=transfer(json.loads(path.read_text()))
        print(f'm={m} analytic design {lo}/{d} < omega < {hi}/{d}',flush=True)
