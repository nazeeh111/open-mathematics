"""Matched amplitude-noise experiment. Signs are enumerated modulo a global flip."""
import argparse
import csv
import json
from pathlib import Path
import numpy as np
from search import unit, start, rowsets, values, write
from cyclic import realize
from certify import verify as verify_frame
from check_cyclic import verify as verify_cycle

HERE=Path(__file__).resolve().parents[1]
METHODS=('design','harmonic','cyclic','tight','gaussian')
LEVELS=(0.001,0.01,0.05)


def factory(m,method):
    if method=='design':
        name=f'm{m}-refined' if m in (5,8) else f'm{m}'
        r=json.loads((HERE/f'certificates/frames/{name}.json').read_text())
        verify_frame(r)
        return unit(r['rows'])
    if method=='cyclic':
        r=json.loads((HERE/f'certificates/cyclic/cyclic-{m}.json').read_text())
        verify_cycle(r)
        return realize(r)
    return start(m,method,90210)


def distance(x,z):
    return np.minimum(np.linalg.norm(x-z,axis=1),np.linalg.norm(x+z,axis=1))


class Decoder:
    def __init__(self,a):
        self.a=a
        n,m=a.shape
        if n>18:
            raise ValueError('exponential reference decoder restricted to at most 18 rows')
        s=np.arange(2**(n-1))[:,None] >> np.arange(n-1)
        self.signs=np.column_stack((np.ones(len(s)),1.-2.*(s%2)))
        self.left=np.linalg.pinv(a)
        proj=a@self.left
        self.i,self.j=np.triu_indices(n,1)
        self.lookup=(self.signs[:,self.i]*self.signs[:,self.j])*proj[self.i,self.j]
    def solve(self,b,batch=128):
        """Maximize ||P diag(sign) b||²; diagonal and the factor two are common."""
        if not np.all(b>=0):
            raise ValueError('amplitudes must be nonnegative')
        out=[]
        for begin in range(0,len(b),batch):
            z=b[begin:begin+batch]
            k=np.argmax(self.lookup@(z[:,self.i]*z[:,self.j]).T,axis=0)
            out.append((z*self.signs[k])@self.left.T)
        return np.vstack(out)


def extremal(a):
    sets=rowsets(a)
    s=sets[values(a,sets).argmin()]
    u=np.linalg.svd(a[s])[2][-1]
    v=np.linalg.svd(np.delete(a,s,axis=0),full_matrices=True)[2][-1]
    return (u+v)/2,(u-v)/2,float(np.linalg.svd(a[s],compute_uv=False)[-1])


def check_decoder(dec,x,y):
    a=dec.a
    clean=np.abs(x@a.T)
    if distance(x,dec.solve(clean)).max()>1e-8:
        raise ArithmeticError('noiseless reconstruction failed')
    for b in y:
        costs=np.linalg.norm((dec.signs*b)@(np.eye(len(a))-a@dec.left),axis=1)
        z=dec.solve(b[None,:])[0]
        if abs(np.linalg.norm(abs(a@z)-b)-costs.min())>2e-9:
            raise ArithmeticError('direct sign enumeration disagrees')


def run(m,method,trials,seed,folder):
    cfg={'version':1,'m':m,'method':method,'trials':trials,'seed':seed,'levels':list(LEVELS)}
    dest=folder/f'{m}-{method}.json'
    a=factory(m,method)
    x1,x2,w=extremal(a)
    d=distance(x1[None,:],x2[None,:])[0]
    if abs(d-1)>1e-10 or abs(np.linalg.norm(abs(a@x1)-abs(a@x2))-w)>1.e-10:
        raise ArithmeticError('worst pair failed')
    rng=np.random.default_rng(seed+m)
    x=unit(rng.standard_normal((trials,m)))
    noise=rng.standard_normal((trials,2*m-1))/np.sqrt(m)
    dec=Decoder(a)
    clean=abs(x@a.T)
    check_decoder(dec,x[:3],np.maximum(0.,clean[:3]+noise[:3]*LEVELS[-1]))
    data={}
    if dest.exists():
        old=json.loads(dest.read_text())
        if old['config']!=cfg or not np.allclose(old['matrix'],a,rtol=0,atol=1e-14):
            raise ValueError(f'changed settings at {dest}')
        data=old['errors']
    for level in LEVELS:
        b=np.maximum(0.,clean+level*noise)
        if str(level) in data:
            # Re-evaluate a saved block before skipping it.
            arr=data[str(level)]
            if not (len(arr)==trials and np.allclose(
                    arr[-4:],distance(x[-4:],dec.solve(b[-4:])),atol=1e-10,rtol=0)):
                raise ValueError('stale experiment')
            continue
        est=dec.solve(b)
        err=distance(x,est)
        if np.any(err*w>2*np.linalg.norm(b-clean,axis=1)+1e-9):
            raise ArithmeticError('deterministic bound exceeded')
        data[str(level)]=err.tolist()
        write(dest,dict(config=cfg,matrix=a.tolist(),omega=w,errors=data))
        print(m,method,level,'median/95%',np.quantile(err,[.5,.95]),flush=True)
    return w,data


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--trials',type=int,default=1024)
    p.add_argument('--seed',type=int,default=20261220)
    p.add_argument('--dir',type=Path,default=Path('.runs/noise'))
    p.add_argument('--dimensions',nargs='+',type=int,default=[4,5,6,7])
    arg=p.parse_args()
    if arg.trials<4:
        p.error('need at least 4 trials')
    rows=[]
    for m in arg.dimensions:
        methods=METHODS+ (('paley',) if m==7 else ())
        results={name:run(m,name,arg.trials,arg.seed,arg.dir) for name in methods}
        for level in LEVELS:
            design=np.array(results['design'][1][str(level)])
            for name,(w,data) in results.items():
                err=np.asarray(data[str(level)])
                rows.append([m,name,level,arg.trials,format(w,'.10g'),
                             *(format(z,'.10g') for z in [np.median(err),np.quantile(err,.95),
                                 np.sqrt(np.mean(err**2)),np.max(err)]),
                             int(np.sum(design<err)),int(np.sum(design>err))])
    with (arg.dir/'noise.csv').open('w',newline='') as f:
        writer=csv.writer(f,lineterminator='\n')
        writer.writerow(['m','method','noise','trials','omega','median','p95','rms','max',
                         'design_smaller','design_larger'])
        writer.writerows(rows)


if __name__=='__main__':
    main()
