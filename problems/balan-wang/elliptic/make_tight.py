"""Evaluate and balance a two-circle grid. Numerical proposals require proof replay."""
import argparse
import json
from pathlib import Path
import sys
import numpy as np
from check_tight import ASPECT,WEIGHT,layout,verify
from search import rowsets,values


def initial(m):
    n0,n1,theta,s=layout(m)
    shift=.5+float(theta)/m
    t=float(ASPECT)
    cols=[]
    for label in range(m%2,m+1,2):
        h=label/(2*m)
        d=min(h*h,(.5-h)**2+float(s)/4)
        parts=[]
        for circle,(a,n) in enumerate(((h,n0),(h+.5,n1))):
            a-=round(a)
            j=np.arange(-12,13)+a
            x=np.arange(n-circle)/n
            e=-np.pi*m*t*(j*j+circle*float(s)/4-d)
            args=np.outer(x-shift,2j*np.pi*m*j)
            part=np.exp(e+args).sum(axis=1)
            if np.max(abs(part))<1.e-285:
                raise ArithmeticError('lost a circle, increase precision')
            parts.append(part)
        z=np.concatenate(parts)
        cols.append(z.real)
        if label not in (0,m):
            cols.append(z.imag)
    return np.column_stack(cols)


def balanced(m):
    x=initial(m)
    n=2*m-1
    z=np.zeros(n)
    def evaluate(z):
        q=np.linalg.qr(x*np.exp(.5*z)[:,None])[0]
        p=q@q.T
        return q,p,np.diag(p)-m/n
    for _ in range(40):
        q,p,g=evaluate(z)
        if np.max(abs(g))<5.e-14:
            return q*np.sqrt(n/m),np.exp(z/2)
        h=np.linalg.solve(np.diag(np.diag(p))-p*p+1./n,g)
        h-=h.mean()
        step=1.
        while step>=2.**-40:
            w=z-step*h
            if np.max(abs(w))<100 and np.linalg.norm(evaluate(w)[2])<np.linalg.norm(g):
                z=w
                break
            step/=2
        else:
            raise ArithmeticError('failed to balance numerically')
    raise ArithmeticError('iteration limit')


def certificate(m):
    if not 2<=m<=12:
        raise ValueError('exhaustive search supports 2..12')
    a,v=balanced(m)
    sets=rowsets(a)
    s=values(a,sets)
    j=int(s.argmin())
    den=10**9
    lo=int(den*s[j])-1
    r=dict(format='bw-grid-tight-v1',m=m,weights=[round(x*WEIGHT) for x in v],
           witness=sets[j].tolist(),lo=lo,hi=lo+3,den=den)
    return r


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('m',nargs='+',type=int)
    p.add_argument('--certify',type=Path,help='output directory for exact tight frame records')
    a=p.parse_args()
    if a.certify is None:
        if len(a.m)!=1:
            p.error('choose one dimension to export rows')
        np.savetxt(sys.stdout,balanced(a.m[0])[0],delimiter=',',fmt='%.17g')
    else:
        a.certify.mkdir(parents=True,exist_ok=True)
        for m in a.m:
            f=a.certify/f'tight-{m}.json'
            exists=f.exists()
            r=json.loads(f.read_text()) if exists else certificate(m)
            if r['m']!=m:
                raise ValueError('wrong dimension')
            print(verify(r),flush=True)
            if not exists:
                with f.open('x') as out:
                    json.dump(r,out,indent=2)
                    out.write('\n')
