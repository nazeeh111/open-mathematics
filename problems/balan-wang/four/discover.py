"""Numerical search for the rank-four certificates, separate from verification."""
import argparse
import json
from pathlib import Path
import itertools
import numpy as np
from scipy.optimize import minimize, linprog
import patterns
from equilibrium import unpack
from exact import SCALE
from propose import equilibrium,center,make_record,save
from verify import BASES,INDEX,check_case

SETS=np.array(BASES)


def fit(x):
    """Optimize the signed least singular value while retaining the target signs."""
    s0=np.sign(np.linalg.det(x[SETS]))
    cache={}
    def cons(z):
        if 'z' not in cache or not np.array_equal(z,cache['z']):
            a=z[:-1].reshape(7,4)
            h=a[SETS]
            u,s,v=np.linalg.svd(h)
            sign=np.sign(np.linalg.det(h))*s0
            g=np.zeros((35,7,4))
            g[np.arange(35)[:,None],SETS]=u[:,:,-1,None]*v[:,None,-1,:]*sign[:,None,None]
            cache.update(z=z.copy(),v=s[:,-1]*sign-z[-1],j=np.c_[g.reshape(35,-1),-np.ones(35)])
        return cache
    def eqjac(z):
        g=np.zeros((7,7,4))
        g[np.arange(7),np.arange(7)]=2*z[:-1].reshape(7,4)
        return np.c_[g.reshape(7,28),np.zeros(7)]
    initial=np.linalg.svd(x[SETS],compute_uv=False)[:,-1].min()
    res=minimize(lambda z:-z[-1],np.r_[x.ravel(),initial],jac=lambda z:np.r_[np.zeros(28),-1],
        method='SLSQP',constraints=[
        {'type':'ineq','fun':lambda z:cons(z)['v'],'jac':lambda z:cons(z)['j']},
        {'type':'eq','fun':lambda z:np.sum(z[:-1].reshape(7,4)**2,axis=1)-1,'jac':eqjac}],
        options={'ftol':1.e-13,'maxiter':120})
    a=res.x[:-1].reshape(7,4)
    a/=np.linalg.norm(a,axis=1,keepdims=True)
    if not np.all(np.sign(np.linalg.det(a[SETS]))==s0):
        raise ArithmeticError('crossed a wall')
    return a


def tangent(a):
    p=np.abs(np.linalg.det(a[SETS]))
    e=np.eye(35)
    mat=[]
    differences=[]
    for h in itertools.combinations(range(7),2):
        for four in itertools.combinations(sorted(set(range(7))-set(h)),4):
            pair=[]
            for j in four[1:]:
                i=INDEX[tuple(sorted(h+(four[0],j)))]
                k=INDEX[tuple(sorted(h+tuple(set(four)-{four[0],j})))]
                pair.append((p[i]*p[k],e[i]+e[k]))
            (w,u),(y,v),(z,s)=sorted(pair,key=lambda t:-t[0])
            mat.append(u-(y*v+z*s)/w)
            differences.append(v-s)
    return np.array(mat),np.array(differences)


def weighted_edges(a,active,u,v):
    y=np.zeros((len(active),7))
    y[np.arange(len(active))[:,None],SETS[active]]=v
    d=(y*y).sum(axis=0)
    test=d[:,None]*a@np.linalg.solve(u.T@u,u.T)
    eye=np.eye(35)
    g=np.zeros(35)
    gram=np.zeros((35,35))
    for l,idx in enumerate(active):
        s=BASES[idx]
        for j in sorted(set(range(7))-set(s)):
            q=a[j]@np.linalg.inv(a[list(s)])
            for k,i in enumerate(s):
                e=eye[INDEX[tuple(sorted(set(s)-{i}|{j}))]]-eye[idx]
                c=q[k]*test[j,l]*v[l,k]
                if c<=0:
                    raise ArithmeticError('exchange sign failure')
                g+=c*e
                gram+=.2*c*np.outer(e,e)
    return g,gram


def multipliers(g,gram,mat,contrasts):
    proj=np.linalg.svd(mat.T,full_matrices=False)[0][:,:22].T
    cuts=[]
    rhs=[]
    for step in range(150):
        x=linprog(np.r_[np.ones(105)*1e-6,np.ones(105)],
             A_ub=np.array(cuts) if step else None,b_ub=np.array(rhs) if step else None,
             A_eq=proj@np.c_[mat.T,-mat.T],b_eq=proj@g,bounds=(0,None),method='highs',
             options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
        if not x.success:
            raise ArithmeticError('could not find dual multipliers')
        pos,neg=np.split(x.x,2)
        h=gram-contrasts.T@(neg[:,None]*contrasts)/8+np.ones((35,35))/35
        val,q=np.linalg.eigh(h)
        if val[0]>5e-5:
            return pos-neg
        for i in np.flatnonzero(val<1e-4):
            w=q[:,i]
            cuts.append(np.r_[np.zeros(105),.125*(contrasts@w)**2])
            rhs.append(w@gram@w-1.e-4)
    raise ArithmeticError('cut budget exceeded')


def propose(x):
    a=fit(x)
    labels,z=equilibrium(a)
    active=[BASES[i] for i in labels]
    root=center(labels,z)
    a,t,u,v,_=unpack([v/SCALE for v in root],active)
    a,u,v=map(np.asarray,(a,u,v))
    g,h=weighted_edges(a,labels,u,v)
    mat,y=tangent(a)
    alpha=multipliers(g,h,mat,y)
    return make_record(a,mat,alpha,polished=(labels,root))


def search(folder,seed,limit,requested):
    classes=list(patterns.classes())
    index={z:i for i,(_,orbit) in enumerate(classes) for z in orbit}
    def identify(x):
        s=tuple(map(int,np.sign(np.linalg.det(x[SETS]))))
        return index[next(patterns.normalforms(patterns.complement(s),True))]
    remaining=set(requested)
    for k in sorted(remaining):
        path=folder/f'class-{k:02}.json'
        if path.exists():
            t,z=check_case(json.loads(path.read_text()))
            if index[next(patterns.normalforms(z,True))]!=k:
                raise ValueError('checkpoint class changed')
            remaining.remove(k)
            print('Rechecked',path,flush=True)
    rng=np.random.default_rng(seed)
    for it in range(limit):
        if not remaining:
            return
        x=rng.normal(size=(7,4))
        x/=np.linalg.norm(x,axis=1)[:,None]
        k=identify(x)
        if k in remaining:
            try:
                r=propose(x)
                save(folder/f'class-{k:02}.json',r)
                remaining.remove(k)
            except ArithmeticError as err:
                print(it,k,err,flush=True)
    if remaining:
        raise ArithmeticError(f'not covered: {sorted(remaining)}')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--folder',type=Path,default=Path('.runs/four'))
    p.add_argument('--seed',type=int,default=618311)
    p.add_argument('--limit',type=int,default=5000)
    p.add_argument('--classes',type=int,nargs='+',default=list(range(11)))
    args=p.parse_args()
    search(args.folder,args.seed,args.limit,args.classes)
