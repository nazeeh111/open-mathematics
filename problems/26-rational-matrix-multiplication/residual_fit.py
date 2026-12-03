"""Joint least-squares fit seeking a one-product saving on a specified residual."""
from pathlib import Path
from argparse import ArgumentParser
import numpy as np
from scipy.optimize import least_squares
from flips import load


def fit(seed,indices,starts,steps):
    terms=load(seed)
    slots=[terms[i] for i in indices]
    rank=len(slots)-1
    orig=[np.array([[x*(float(s) if a==0 else 1.) for x in f[a]] for f,s in slots]).T for a in range(3)]
    qs=[np.linalg.svd(x,full_matrices=False)[0][:,:np.linalg.matrix_rank(x)] for x in orig]
    factors=[q.T@x for q,x in zip(qs,orig)]
    dims=[x.shape[0] for x in factors]
    ends=np.cumsum([0]+[n*rank for n in dims])
    target=np.einsum('ir,jr,kr->ijk',*factors)
    norm=np.linalg.norm(target)
    def unpack(v):
        return [v[ends[i]:ends[i+1]].reshape(dims[i],rank) for i in range(3)]
    def residual(v):
        return ((np.einsum('ir,jr,kr->ijk',*unpack(v))-target)/norm).ravel()
    def jac(v):
        a,b,c=unpack(v)
        mats=[np.einsum('ih,jr,kr->ijkhr',np.eye(dims[0]),b,c),
              np.einsum('ir,jh,kr->ijkhr',a,np.eye(dims[1]),c),
              np.einsum('ir,jr,kh->ijkhr',a,b,np.eye(dims[2]))]
        return np.concatenate([m.reshape(target.size,-1) for m in mats],axis=1)/norm
    rng=np.random.default_rng(sum(1<<i for i in indices))
    best=np.inf
    for start in range(starts):
        f=[np.delete(x,start%len(indices),axis=1) for x in factors]
        initial=np.concatenate([(m+.02*rng.normal(size=m.shape)).ravel() for m in f])
        result=least_squares(residual,initial,jac=jac,method='lm',max_nfev=steps)
        error=np.linalg.norm(result.fun)
        best=min(best,error)
        if error<1e-8:
            np.savez('residual-candidate.local.npz',*(q@m for q,m in zip(qs,unpack(result.x))))
            break
    print('slots',*[i+1 for i in indices],'relative residual',best,flush=True)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('seed',type=Path)
    p.add_argument('supports',type=Path)
    p.add_argument('--starts',type=int,default=12)
    p.add_argument('--steps',type=int,default=150)
    args=p.parse_args()
    for line in args.supports.read_text().splitlines():
        fit(args.seed,list(map(int,line.split('#')[0].split())),args.starts,args.steps)
