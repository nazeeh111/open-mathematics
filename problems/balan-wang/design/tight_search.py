"""Optimize under exact unit-row and tight-frame constraints, then certify by balancing.

The iteration works in floating point. Its output is only a proposal until it
passes check_balance.py. Store the best balanced iterate after each working-set step.
"""
from pathlib import Path
import argparse
import json
import numpy as np
from scipy.optimize import minimize
from balance import scale_rows,propose
from reduce import load_record
from search import values,subgrad,rowsets,write


def eq_value_jac(a):
    n,m=a.shape
    rows=np.sum(a*a,axis=1)-1
    jac=np.zeros((n,n,m))
    jac[np.arange(n),np.arange(n)]=2*a
    # Drop one column norm equation, which is forced by the others.
    left,right=np.triu_indices(m)
    left,right=left[:-1],right[:-1]
    g=(a.T@a-np.eye(m)*(n/m))[left,right]
    t=np.zeros((len(left),n,m))
    idx=np.arange(len(left))
    t[idx,:,left]=a[:,right].T
    t[idx,:,right]+=a[:,left].T
    return np.r_[rows,g],np.vstack([jac.reshape(n,-1),t.reshape(len(left),-1)])


def solve(a,active,sets,steps):
    n,m=a.shape
    cache={}
    best=[float(values(a,sets).min()),a.copy()]
    def eval_constraints(z):
        if 'z' not in cache or not np.array_equal(cache['z'],z):
            b=z[:-1].reshape(n,m)
            f,j=eq_value_jac(b)
            s,g=subgrad(b,active)
            q=np.zeros((len(s),n,m))
            q[np.arange(len(s))[:,None],active,:]=g
            cache.update(z=z.copy(),f=f,j=np.c_[j,np.zeros(len(f))],v=s-z[-1],
                         h=np.c_[q.reshape(len(s),-1),-np.ones(len(s))])
        return cache
    def accept(z):
        # Test the whole critical measurement problem on a rebalanced iterate.
        if z[-1]<best[0]-1e-8 or np.max(abs(eval_constraints(z)['f']))>.1:
            return
        b=scale_rows(z[:-1].reshape(n,m))
        low=float(values(b,sets).min())
        if low>best[0]:
            best[:]=low,b
    result=minimize(lambda z:-z[-1],np.r_[a.ravel(),best[0]],jac=lambda z:np.r_[np.zeros(a.size),-1.],
                    method='SLSQP',constraints=[
                        dict(type='eq',fun=lambda z:eval_constraints(z)['f'],
                             jac=lambda z:eval_constraints(z)['j']),
                        dict(type='ineq',fun=lambda z:eval_constraints(z)['v'],
                             jac=lambda z:eval_constraints(z)['h'])],
                    callback=accept,options=dict(maxiter=steps,ftol=1e-13))
    trial=scale_rows(result.x[:-1].reshape(n,m))
    failed=np.flatnonzero(values(trial,sets)<result.x[-1]+1.e-9)
    return best,failed


def optimize(path,directory,steps=80,rounds=6):
    a=scale_rows(load_record(path))
    n,m=a.shape
    stamp=directory/'.runs'/path.name
    dest=directory/path.name
    state={'source':json.loads(path.read_text()),'steps':steps,'version':1}
    sets=rowsets(a)
    scores=values(a,sets)
    selected=set(np.argsort(scores)[:min(len(sets),2*n*m)].tolist())
    history=[float(scores.min())]
    if stamp.exists():
        data=json.loads(stamp.read_text())
        if data['settings']!=state:
            raise ValueError('checkpoint settings')
        history=data['history']
        selected=set(data['active'])
        a=np.asarray(data['matrix'])
        if np.max(abs(eq_value_jac(a)[0]))>1e-11 or abs(values(a,sets).min()-history[-1])>1e-10:
            raise ValueError('checkpoint frame failed replay')
        if data['finished']:
            rounds=0
    for _ in range(len(history)-1,rounds):
        (score,a),bad=solve(a,sets[sorted(selected)],sets,steps)
        history.append(score)
        added=set(bad.tolist())-selected
        selected.update(added)
        write(stamp,dict(settings=state,history=history,matrix=a.tolist(),
                         active=sorted(selected),finished=not added))
        print(path.name,len(selected),history,flush=True)
        if not added:
            break
    r=propose(a)
    if dest.exists() and json.loads(dest.read_text())!=r:
        raise ValueError('refusing to replace a different certificate, choose a new output directory')
    write(dest,r)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('files',nargs='+',type=Path)
    p.add_argument('--dir',type=Path,default=Path('.runs/tight'))
    p.add_argument('--steps',type=int,default=80)
    p.add_argument('--rounds',type=int,default=6)
    a=p.parse_args()
    for file in a.files:
        optimize(file,a.dir,a.steps,a.rounds)
