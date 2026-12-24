"""Exact existence and two-sided stability certificate for a unit-norm tight frame.

The frame is the log-determinant balancing of a supplied integer matrix. The
certificate bounds the needed row scalings and tests every critical submatrix.
"""
import argparse
from fractions import Fraction as F
import json
from math import lcm
from pathlib import Path
from certify import check_format, check_lower, positive_definite, require


def projection(x):
    """Return integer h, q > 0 with h/q = X(X'X)^(-1)X'."""
    m=len(x[0])
    y=list(zip(*x,strict=True))
    a=[[F(sum(t*u for t,u in zip(row,col,strict=True))) for col in y]
       +list(map(F,row)) for row in y]
    for i in range(m):
        p=a[i][i]
        require(p>0,'Gramian is singular')
        a[i]=[z/p for z in a[i]]
        for j in range(m):
            if j!=i:
                t=a[j][i]
                a[j]=[z-t*w for z,w in zip(a[j],a[i],strict=True)]
    q=lcm(*(z.denominator for row in a for z in row[m:]))
    u=[[int(q*z) for z in row[m:]] for row in a]
    h=[[sum(v*w for v,w in zip(r,b,strict=True)) for b in zip(*u,strict=True)] for r in x]
    require(all(h[i][j]==h[j][i] for i in range(len(h)) for j in range(len(h))),
            'asymmetric projection')
    return h,q


def conditions(record):
    require(record['format']=='bw-balanced-v1','format')
    x,m,w,lo,hi,d=check_format(dict(record,format='bw-direction-v1'))
    n=len(x)
    r,k=record['inverse_radius'],record['inverse_gap']
    require(type(r) is int and r>2*m and type(k) is int and k>1,'inverse parameters')
    # At the origin Hess F = diag(P) - (P_ij^2). Certify a spectral
    # gap > 1/k on the orthogonal complement of the constant vector.
    h,q=projection(x)
    mat=[[k*n*((a*q if i==j else 0)-v*v)+q*q*(k-(n if i==j else 0))
          for j,v in enumerate(h[i])] for i,a in enumerate(h[j][j] for j in range(n))]
    require(positive_definite(mat),'missing Hessian gap')
    g2=sum((n*h[i][i]-m*q)**2 for i in range(n))
    require((r*r*k)**2*g2 < ((r-2*m)*n*q)**2,'gradient too large for radius')
    # Radius rho=1/r. The squared score after exact balancing is at
    # least (1-2*rho) and at most 1/(1-2*rho) times the score at zero.
    upper=[[r*n*d*d*h[i][j]-((r-2)*m*hi*hi*q if i==j else 0) for j in w] for i in w]
    require(not positive_definite(upper),'upper witness')
    lower=[[(r-2)*n*d*d*z-(r*m*lo*lo*q if i==j else 0)
            for j,z in enumerate(row)] for i,row in enumerate(h)]
    return lower,m


def verify(record):
    lower,m=conditions(record)
    lo,hi,d,r=(record[k] for k in ('lo','hi','den','inverse_radius'))
    count=check_lower(lower,m)
    return f'm={m}: {lo}/{d} < balanced omega <= {hi}/{d}, {count} bases, radius 1/{r}'


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('files',nargs='+',type=Path)
    for path in p.parse_args().files:
        print(verify(json.loads(path.read_text())),flush=True)
