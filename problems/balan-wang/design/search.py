"""Optimize real critical-size designs. Numerical search only, see certify.py."""
import argparse
import itertools
import json
import math
import os
from pathlib import Path
import time
import numpy as np
from scipy.optimize import minimize


def unit(x):
    a = np.asarray(x, dtype=float)
    d = np.linalg.norm(a,axis=1,keepdims=True)
    if not np.all(np.isfinite(d)) or np.any(d == 0):
        raise ValueError('nonzero finite directions required')
    return a / d


def harmonic(m):
    """Real form of m consecutive Fourier modes, with a half shift if m is even."""
    t = np.arange(2*m-1) * (2*np.pi/(2*m-1))
    cols = [np.ones_like(t)] if m % 2 else []
    for j in range(m//2):
        arg = (j+1 if m%2 else j+0.5)*t
        cols.extend((np.sqrt(2)*np.cos(arg),np.sqrt(2)*np.sin(arg)))
    return unit(np.column_stack(cols))


def paley(m):
    """Harmonic quadratic-residue frame on a prime cyclic group."""
    p=2*m-1
    if p%4!=1 or any(p%i==0 for i in range(2,math.isqrt(p)+1)):
        raise ValueError('2m-1 must be a prime congruent to 1 modulo 4')
    t=np.arange(p)*(2*np.pi/p)
    cols=[np.ones(p)]
    for j in sorted({(i*i)%p for i in range(1,p)}):
        if j<m:
            cols.extend((np.sqrt(2)*np.cos(j*t),np.sqrt(2)*np.sin(j*t)))
    return unit(np.column_stack(cols))


def seidel(m):
    """One deletion of the Paley conference frame. The constant column has weight 1/p."""
    a=paley(m)
    a[:,0]*=2.**(-.5)
    return unit(a)


def ico(m):
    """Five of the six equiangular lines through opposite icosahedron vertices."""
    if m!=3:
        raise ValueError('icosahedral construction needs m=3')
    f=(1+np.sqrt(5))/2
    return unit([[0,1,f],[0,1,-f],[1,f,0],[1,-f,0],[f,0,1]])


def start(m,kind,seed):
    if m<2:
        raise ValueError('m >= 2 required')
    rng=np.random.default_rng(seed)
    if kind=='gaussian':
        return unit(rng.standard_normal((2*m-1,m)))
    if kind=='vandermonde':
        return unit(np.vander(np.linspace(-1,1,2*m-1),m,increasing=True))
    if kind=='harmonic':
        return harmonic(m)
    if kind=='paley':
        return paley(m)
    if kind=='seidel':
        return seidel(m)
    if kind=='ico':
        return ico(m)
    if kind=='tight':
        return unit(np.linalg.qr(rng.standard_normal((2*m-1,m)))[0])
    raise ValueError(kind)


def rowsets(a):
    n,m=a.shape
    if n!=2*m-1 or m<2:
        raise ValueError('expected (2m-1) by m array, m >= 2')
    return np.array(list(itertools.combinations(range(n),m)), dtype=np.int32)


def values(a,sets,chunk=4096):
    return np.concatenate([np.linalg.svd(a[sets[i:i+chunk]],compute_uv=False)[:,-1]
                           for i in range(0,len(sets),chunk)])


def subgrad(a,active):
    # Each row of jac is the differential of one simple least singular value.
    u,s,vt=np.linalg.svd(a[active],full_matrices=False)
    return s[:,-1], u[:,:,-1,None]*vt[:,None,-1,:]


def smooth(a,sets,tau,steps):
    n,m=a.shape
    best=[float(values(a,sets).min()),a.copy()]
    def objective(x):
        raw=x.reshape(n,m)
        b=unit(raw)
        v=values(b,sets)
        low=float(v.min())
        if low>best[0]:
            best[:]=low,b
        # Terms below exp(-36) are discarded for the gradient.
        idx=v<=low+36*tau
        w=np.exp((low-v)/tau)
        g=np.zeros_like(b)
        _,d=subgrad(b,sets[idx])
        np.add.at(g,sets[idx],d*(w[idx]/w.sum())[:,None,None])
        g-=b*np.sum(b*g,axis=1,keepdims=True)
        g/=np.linalg.norm(raw,axis=1,keepdims=True)
        return -low+tau*math.log(w.sum()),-g.ravel()
    minimize(objective,a.ravel(),jac=True,method='L-BFGS-B',
             options={'maxiter':steps,'ftol':1e-14,'gtol':1e-10,'maxls':30})
    return best[1]


def polish(a,sets,steps,rounds=5):
    """Local epigraph step with a growing working set. Score every trial globally."""
    n,m=a.shape
    scores=values(a,sets)
    best=[float(scores.min()),a.copy()]
    selected=set(np.argsort(scores)[:min(len(sets),2*n*m)].tolist())
    for _ in range(rounds):
        ids=sorted(selected)
        active=sets[ids]
        z0=np.r_[a.ravel(),scores.min()]
        last={}
        def cons(z):
            if 'z' not in last or not np.array_equal(z,last['z']):
                raw=z[:-1].reshape(n,m)
                b=unit(raw)
                s,g=subgrad(b,active)
                g-=b[active]*np.sum(g*b[active],axis=2,keepdims=True)
                g/=np.linalg.norm(raw,axis=1)[active,None]
                jac=np.zeros((len(ids),n,m))
                jac[np.arange(len(ids))[:,None],active,:]=g
                last.update(z=z.copy(),v=s-z[-1],g=np.c_[jac.reshape(len(ids),-1),-np.ones(len(ids))])
            return last
        def accepted(z):
            b=unit(z[:-1].reshape(n,m))
            v=float(values(b,sets).min())
            if v>best[0]:
                best[:]=v,b
        result=minimize(lambda z:-z[-1],z0,jac=lambda z:np.r_[np.zeros(n*m),-1.],
                        method='SLSQP',constraints={'type':'ineq','fun':lambda z:cons(z)['v'],
                        'jac':lambda z:cons(z)['g']},callback=accepted,
                        options={'maxiter':steps,'ftol':1e-12})
        a=unit(result.x[:-1].reshape(n,m))
        scores=values(a,sets)
        bad=set(np.flatnonzero(scores<result.x[-1]+1e-9).tolist())-selected
        if not bad:
            break
        selected.update(bad)
        a=best[1]
        scores=values(a,sets)
    return best[1]


def write(path,record):
    path=Path(path)
    path.parent.mkdir(parents=True,exist_ok=True)
    tmp=path.with_suffix('.tmp-'+str(os.getpid()))
    tmp.write_text(json.dumps(record,indent=2,allow_nan=False)+'\n')
    os.replace(tmp,path)


def design(m,kind,seed,steps,polish_steps,path):
    cfg=dict(m=m,kind=kind,seed=seed,steps=steps,polish_steps=polish_steps,version=1)
    path=Path(path)
    a=start(m,kind,seed)
    sets=rowsets(a)
    v0=float(values(a,sets).min())
    history=[v0]
    if path.exists():
        saved=json.loads(path.read_text())
        if saved.get('config')!=cfg:
            raise ValueError(f'different run already present at {path}')
        a=unit(saved['matrix'])
        history=saved['history']
        if abs(float(values(a,sets).min())-history[-1])>1e-10:
            raise ValueError('checkpoint does not reproduce the last score')
    schedule=(['smooth']*5 if steps else [])+(['polish'] if polish_steps else [])
    for i,stage in enumerate(schedule,start=1):
        if i<len(history):
            continue
        if stage=='smooth':
            a=smooth(a,sets,max(1e-12,history[-1])*[1.,.25,.06,.015,.003][i-1],steps)
        else:
            a=polish(a,sets,polish_steps)
        history.append(float(values(a,sets).min()))
        write(path,dict(config=cfg,history=history,matrix=a.tolist()))
    if not schedule:
        write(path,dict(config=cfg,history=history,matrix=a.tolist()))
    return history


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('m',type=int)
    p.add_argument('--kind',default='gaussian',choices=['gaussian','harmonic','tight','ico','paley','seidel','vandermonde'])
    p.add_argument('--seed',type=int,default=0)
    p.add_argument('--count',type=int,default=1)
    p.add_argument('--steps',type=int,default=60)
    p.add_argument('--polish',type=int,default=80)
    p.add_argument('--dir',type=Path,default=Path('runs'))
    args=p.parse_args()
    if args.m<2 or args.steps<0 or args.polish<0 or args.count<1:
        p.error('m must be >=2 and count positive, with nonnegative step counts')
    for seed in range(args.seed,args.seed+args.count):
        before=time.monotonic()
        out=args.dir/f'm{args.m}-{args.kind}-{seed}.json'
        scores=design(args.m,args.kind,seed,args.steps,args.polish,out)
        print(out,' '.join('%.8g'%v for v in scores),'%.2fs'%(time.monotonic()-before),flush=True)


if __name__=='__main__':
    main()
