"""Certify the exactly balanced, unequal elliptic grids.

Generate a record with make_tight.py. This verifier only uses the standard
library. The projected row Gramian is enclosed with interval elimination.
A rounded center and explicit spectral slack reduce all subsequent matrix
tests to integer comparisons. See README.md for the perturbation estimates.
"""
import argparse
from fractions import Fraction as F
import json
from math import lcm
from pathlib import Path
import sys
from finite import D, require, error, gaussian, phase, rounded
from split import ASPECT,SPLIT
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'design'))
from certify import check_lower,positive_definite

M=10**19
R=10**9
K=256
WEIGHT=10**14


def layout(m):
    require(type(m) is int and 2<=m<=256,'expected 2 <= m <= 256')
    extra=(SPLIT*m)//1
    u,v=m+extra,m-extra
    return u,v,F(1,2*lcm(u,v)),F(extra,m)


def sections(m):
    """One real basis of the exact evaluation space after fixed row scaling."""
    n0,n1,theta,s=layout(m)
    require(m<=24,'interval verification for 2 <= m <= 24')
    shift=F(1,2)+theta/m
    cols=[]
    for label in range(m%2,m+1,2):
        h=F(label,2*m)
        # Multiply circle 1 by exp(-pi*m*t*s/4) and rescale each column by
        # its dominant Gaussian. These preserve the class under balancing.
        d=min(h*h,(F(1,2)-h)**2+s/4)
        re=[]
        im=[]
        for circle,(a,n) in enumerate(((h,n0),(h+F(1,2),n1))):
            a-=round(a)
            # An omitted |k| >= 13 has (k+a)^2-d >= |k|(|k|-1).
            # The tail is < 10^-55 since pi*m*t > 4.
            weights=[(k+a,gaussian(m*ASPECT*((k+a)**2+circle*s/4-d))) for k in range(-12,13)]
            for j in range(n-circle):
                x=y=error(F(1,D))
                arg=m*(F(j,n)-shift)
                for v,w in weights:
                    if w.b<=1:
                        x+=error(w)
                        y+=error(w)
                    else:
                        c,si=phase(v*arg)
                        x+=w*c
                        y+=w*si
                re.append(x)
                im.append(y)
        cols.append(re)
        if label not in (0,m):
            cols.append(im)
    require(len(cols)==m,'basis size')
    return [list(row) for row in zip(*cols,strict=True)]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def projection(a):
    # Interval Gauss-Jordan on (A^T A | A^T), using positive pivots only.
    b=list(zip(*a,strict=True))
    m=len(b)
    h=[[dot(x,y) for y in b]+list(x) for x in b]
    for i in range(m):
        v=h[i][i]
        h[i]=[x/v for x in h[i]]
        for j in range(m):
            if i!=j:
                z=h[j][i]
                h[j]=[x-z*y for x,y in zip(h[j],h[i],strict=True)]
    sol=list(zip(*(row[m:] for row in h),strict=True))
    return [[dot(x,y) for y in sol] for x in a]


def check_projection(h,m,witness,lo,hi,den):
    """Verify a rounded orthogonal projection with entry error <= 1/M."""
    n=2*m-1
    # Diagonal gradient has entry error 1/M. Use n times max norm.
    change=max(abs(n*h[i][i]-m*M) for i in range(n))+n
    require(R*R*K*change < (R-2*m)*M,'balance residual')
    # Hess F = diag(P)-P.*P, so each entry error is at most 4/M.
    # Test Hess F > 1/K on the sum-zero subspace by adding the mean projector.
    gap=[[K*(n*((x*M if i==j else 0)-x*x)+M*M)
          -(n*M*M+4*K*n*n*M if i==j else 0)
          for j,x in enumerate(row)] for i,row in enumerate(h)]
    require(positive_definite(gap),'balancing Hessian')
    # A restriction to m rows and columns costs at most m/M. Balancing
    # costs factors 1-2/R and its reciprocal on squared singular values.
    low=[[n*(R-2)*den*den*(x-(m if i==j else 0))
           -(m*M*R*lo*lo if i==j else 0)
          for j,x in enumerate(row)] for i,row in enumerate(h)]
    high=[[n*R*den*den*(h[i][j]+(m if i==j else 0))
            -(m*M*(R-2)*hi*hi if i==j else 0)
           for j in witness] for i in witness]
    require(not positive_definite(high),'upper test')
    return check_lower(low,m)


def verify(record):
    require(record['format']=='bw-grid-tight-v1','format')
    m=record['m']
    layout(m)
    require(m<=24,'certificate size')
    v=record['weights']
    w=record['witness']
    lo,hi,den=[record[z] for z in ('lo','hi','den')]
    require(type(v) is list and len(v)==2*m-1 and all(type(x) is int and x>0 for x in v),'weights')
    require(type(w) is list and len(w)==m and all(type(j) is int and 0<=j<2*m-1 for j in w)
            and w==sorted(set(w)),'witness')
    require(all(type(x) is int for x in (lo,hi,den)) and 0<lo<hi and den>0,'bracket')
    rows=sections(m)
    p=projection([[z*F(r,WEIGHT) for z in row] for r,row in zip(v,rows,strict=True)])
    h=rounded(p,19)
    for i,row in enumerate(h):
        for j,y in enumerate(row):
            x=p[i][j]
            require(y==h[j][i] and (y-1)*D<=x.a*M<=x.b*M<=(y+1)*D,'projection error')
    count=check_projection(h,m,w,lo,hi,den)
    return f'm={m}, analytic tight frame {lo}/{den} < omega <= {hi}/{den}, {count} bases'


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('records',nargs='+',type=Path)
    for file in p.parse_args().records:
        print(verify(json.loads(file.read_text())),flush=True)
