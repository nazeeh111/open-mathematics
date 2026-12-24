"""Convert a critical frame to unit norm tight form and certify it.

Accepts integer directions, cyclic primal/dual certificates or local search states.
The exact output is specified implicitly. Use realize() for floating-point rows.
"""
import argparse
import json
from pathlib import Path
import numpy as np
from check_balance import verify
from reduce import load_record
from search import rowsets,values,unit,write


def scale_rows(x,steps=100):
    a=unit(x)
    n,m=a.shape
    z=np.zeros(n)
    def state(t):
        q=np.linalg.qr(a*np.exp(.5*t)[:,None])[0]
        p=q@q.T
        g=np.diag(p)-m/n
        return q,p,g
    for _ in range(steps):
        q,p,g=state(z)
        if np.linalg.norm(g)<1.e-13:
            return q*np.sqrt(n/m)
        d=np.linalg.solve(np.diag(np.diag(p))-p*p+1./n,g)
        d-=d.mean()
        t=1.
        while t>1.e-12:
            if t*np.max(abs(d))<100 and np.linalg.norm(state(z-t*d)[2])<np.linalg.norm(g):
                break
            t*=.5
        else:
            raise ArithmeticError('balancing stalled')
        z-=t*d
    raise ArithmeticError('balancing iteration limit')


def realize(record):
    verify(record)
    return scale_rows(record['rows'])


def propose(a):
    b=scale_rows(a)
    x=np.rint(1.e13*b).astype(np.int64)
    b0=np.linalg.qr(x.astype(float))[0]*np.sqrt(len(x)/x.shape[1])
    sets=rowsets(b0)
    v=values(b0,sets)
    i=int(v.argmin())
    d=10**9
    lo=int(d*v[i])-1
    r=dict(format='bw-balanced-v1',rows=x.tolist(),lo=lo,hi=lo+3,den=d,
           witness=sets[i].tolist(),inverse_gap=128,inverse_radius=10**9)
    print(verify(r),flush=True)
    return r


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('files',nargs='+',type=Path)
    p.add_argument('--dir',type=Path,default=Path('.runs/balanced'))
    args=p.parse_args()
    for path in args.files:
        source=load_record(path)
        out=args.dir/path.name
        if out.exists():
            old=json.loads(out.read_text())
            print(verify(old),flush=True)
            # A common orthogonal transformation does not change the Gramian.
            b=scale_rows(source)
            test=scale_rows(old['rows'])
            if not np.allclose(b@b.T,test@test.T,atol=1e-10,rtol=0):
                raise ValueError('checkpoint belongs to another input')
        else:
            write(out,propose(source))
