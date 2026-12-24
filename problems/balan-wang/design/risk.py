"""Evaluate quadratic and cubic MSE coefficients for the clipped-amplitude model.

Deterministic analytic formula, evaluated here in floating point. The noise is
t times a standard Gaussian in each amplitude before clipping. The experiment
parameter sigma equals sqrt(m)*t.
"""
import argparse
import json
import math
from pathlib import Path
import numpy as np
from balance import realize
from reduce import load_record


def factor(h):
    if not (0<h<1):
        raise ValueError('leverage must be strictly between 0 and 1')
    x=math.sqrt(h/(1-h))
    return 2/(3*math.sqrt(2*math.pi))*(-1+3*x+2*x**3+2/(1-h)**1.5)


def coefficients(a):
    n,m=a.shape
    if n!=2*m-1 or m<2:
        raise ValueError('expected 2m-1 rows in dimension m>=2')
    b=np.linalg.solve(a.T@a,a.T)
    h=np.diag(a@b)
    c=math.exp(math.lgamma(m/2)-math.lgamma((m-1)/2))/math.sqrt(math.pi)
    return (float((b*b).sum()),
            2*c*sum(float(v@v)*factor(p)/float(np.linalg.norm(row))
                    for v,p,row in zip(b.T,h,a,strict=True)))


def integral(h):
    """Independent quadrature for the one-row integral in designs.tex."""
    from scipy.integrate import quad
    def phi(x):
        return math.exp(-.5*x*x)/math.sqrt(2*math.pi)
    def tail(x):
        return .5*math.erfc(x/math.sqrt(2))
    c=math.sqrt((1-h)/h)
    def f(u):
        clip=(u*u-1)*tail(u)-u*phi(u)
        flip=4*(u*(1-tail(u))+phi(u))*(u*tail(c*u)+c*phi(c*u))
        return clip+flip
    return quad(f,0,math.inf,epsabs=1.e-12,epsrel=1.e-12)[0]


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('paths',nargs='+',type=Path)
    args=p.parse_args()
    for path in args.paths:
        r=json.loads(path.read_text())
        a=realize(r) if r.get('format')=='bw-balanced-v1' else load_record(path)
        q,c=coefficients(a)
        print(path,'MSE quadratic',q,'cubic',c,flush=True)
