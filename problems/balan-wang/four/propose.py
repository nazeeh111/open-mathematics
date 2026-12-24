"""Numerical proposal and fixed-point Newton refinement for seven by four frames."""
from pathlib import Path
import json
import itertools
import numpy as np
from scipy.linalg import qr
from scipy.optimize import nnls
from exact import SCALE
from equilibrium import equations,system,inverse_guess
from verify import BASES,FREE,check_case
from patterns import complement,code,normalforms


def equilibrium(a):
    # Orthogonal gauge with lower-triangular initial row block.
    a=a@np.linalg.qr(a[:4].T)[0]
    bs=np.asarray(BASES)
    left,sv,right=np.linalg.svd(a[bs])
    t=sv[:,-1].min()
    active=np.flatnonzero(sv[:,-1]<t+1.e-7)
    v=left[active,:,-1]
    u=right[active,-1,:]
    y=np.zeros((len(active),7))
    y[np.arange(len(active))[:,None],bs[active]]=v
    force=y[:,:,None]*(u[:,None,:]-t*y[:,:,None]*a)
    prob=nnls(np.r_[force.reshape(len(u),-1).T,np.ones((1,len(u)))],
              np.r_[np.zeros(28),1])[0]
    prob/=prob.sum()
    d=prob@y**2
    if min(prob)<=0 or min(d)<=0:
        raise ArithmeticError('wrong active set')
    w=np.sqrt(prob)[:,None]
    z=np.r_[a[np.tril_indices(7,m=4)],t,(w*u).ravel(),(w*v).ravel(),t*d]
    return active.tolist(),z


def center(active,z):
    f=equations([BASES[k] for k in active])
    x=[round(float(u)*SCALE) for u in z]
    for _ in range(5):
        y,j=system(f,x)
        if max(map(abs,y))<10**8*SCALE:
            break
        inverse=inverse_guess(j)
        x=[x[i]-sum(a*b for a,b in zip(row,y,strict=True))//SCALE**2
           for i,row in enumerate(inverse)]
    return x


def make_record(a,relations,alpha,polished=None):
    if polished is None:
        active,z=equilibrium(a)
        root=center(active,z)
    else:
        active,root=polished
    piv=qr(relations[:,FREE].T,pivoting=True,mode='economic')[2][:len(FREE)]
    return dict(format='bw-four-v1',blocks=active,center=root,
                pivots=piv.tolist(),multipliers=[round(float(y)*SCALE) for y in alpha])


def save(path,r):
    t,z=check_case(r)
    print(path.name,code(max(normalforms(z))),t.lo,t.hi,flush=True)
    path.parent.mkdir(exist_ok=True,parents=True)
    if path.exists() and json.loads(path.read_text())!=r:
        raise ValueError('existing certificate differs, choose a fresh output folder')
    path.write_text(json.dumps(r,indent=2)+'\n')
