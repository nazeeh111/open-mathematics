"""Solve cyclic frame design by eigenvector cuts and emit exact primal/dual brackets."""
import argparse
import itertools
import json
import math
from pathlib import Path

import numpy as np
from scipy.optimize import linprog

from check_cyclic import supports,polynomial,verify,upper,roots
from search import write


def representatives(m):
    n=2*m-1
    seen=set()
    rep=[]
    for tail in itertools.combinations(range(1,n),m-1):
        s=(0,)+tail
        if s in seen:
            continue
        rep.append(s)
        seen.update(tuple(sorted(sign*(j-i)%n for j in s)) for i in s for sign in (1,-1))
    return np.array(rep)


def root_data(n,d):
    out=[]
    for j in range(1,(n+1)//2):
        guess=round(d*math.cos(2*math.pi*j/n))
        size=max(16,d//10**12)
        a,b=guess-size,guess+size
        sign=polynomial(a,d,n)>0
        if sign==(polynomial(b,d,n)>0):
            raise ArithmeticError('bad root approximation')
        while a+1<b:
            mid=(a+b)//2
            if (polynomial(mid,d,n)>0)==sign:
                a=mid
            else:
                b=mid
        out.append(a)
    roots(n,d,out)
    return out


def orbit(m,modes,sets):
    n=2*m-1
    f=np.array(modes)
    base=np.cos((2*np.pi/n)*((np.arange(n)[:,None]*f)%n))
    g=base[(sets[:,:,None]-sets[:,None,:])%n]
    k=len(modes)
    w=np.where(f==0,1.,2.)/m
    rays=[]
    cuts=[]
    best=-np.inf
    scale=None
    valid_dual=[]
    for step in range(100):
        vals,v=np.linalg.eigh(g@w)
        idx=np.argsort(vals[:,0])
        low=vals[idx[0],0]
        if low>best:
            best=low
            bestw=w.copy()
        if scale is None:
            scale=max(1.e-7,low)
        for i in idx[:min(len(sets),max(2,k))]:
            t=v[i,:,0]
            ray=np.zeros(n,dtype=np.int64)
            ray[sets[i]]=np.rint(10**12*t).astype(np.int64)
            rays.append(ray.tolist())
            cuts.append(np.einsum('i,ijk,j->k',t,g[i],t))
        if low<1.e-14 and step==0:
            return best,bestw,[[1,rays[0]]]
        data=np.array(cuts)/scale
        # maximize the least Rayleigh bound under nonnegative weights summing to one
        fit=linprog(np.r_[np.zeros(k),-1.],A_ub=np.c_[-data,np.ones(len(data))],
                    b_ub=np.zeros(len(data)),A_eq=[np.r_[np.ones(k),0.]],b_eq=[1.],
                    method='highs',options={'primal_feasibility_tolerance':1e-9,
                                             'dual_feasibility_tolerance':1e-9})
        if not fit.success:
            # Near-duplicate supporting planes can trouble the dual simplex solver.
            # A new objective scale and an interior-point solve give the same cuts.
            newscale=max(scale,1.e-5)
            fit=linprog(np.r_[np.zeros(k),-1.],
                        A_ub=np.c_[-np.asarray(cuts)/newscale,np.ones(len(cuts))],
                        b_ub=np.zeros(len(cuts)),A_eq=[np.r_[np.ones(k),0.]],b_eq=[1.],
                        method='highs-ipm',options={'presolve':False})
            if not fit.success:
                if step and len(valid_dual):
                    return best,bestw,valid_dual
                raise RuntimeError(fit.message)
            scale=newscale
        w=fit.x[:k]
        dual=-fit.ineqlin.marginals
        valid_dual=[[round(10**14*float(x)),r] for x,r in zip(dual,rays) if x>=1.e-14]
        if fit.x[-1]*scale-best < max(1e-14,scale*3e-9):
            break
    return best,bestw,valid_dual


def propose(m,directory,digits=7):
    path=directory/f'cyclic-{m}.json'
    if path.exists():
        r=json.loads(path.read_text())
        if r['m']!=m or r['den']!=10**digits:
            raise ValueError('checkpoint settings differ')
        print('Rechecked',verify(r),flush=True)
        return r
    n=2*m-1
    d=10**25+1  # odd scale keeps the rational root -1/2 off the grid
    left=root_data(n,d)
    sets=representatives(m)
    best=-1
    dual=[]
    for modes in supports(m):
        checkpoint=directory/'.runs'/f'{m}-{"-".join(map(str,modes))}.json'
        if checkpoint.exists():
            state=json.loads(checkpoint.read_text())
            if state['version']!=1 or state['m']!=m or tuple(state['modes'])!=modes:
                raise ValueError('checkpoint metadata')
            val,w,cuts=state['value'],state['w'],state['cuts']
            g=np.cos((2*np.pi/n)*(((sets[:,:,None]-sets[:,None,:])[:,:,:,None]*np.array(modes))%n))
            again=np.min(np.linalg.eigvalsh(g@np.asarray(w)))
            if abs(val-again)>1e-11:
                raise ValueError('checkpoint failed replay')
        else:
            val,w,cuts=orbit(m,modes,sets)
            write(checkpoint,dict(version=1,m=m,modes=list(modes),value=float(val),w=w.tolist(),cuts=cuts))
        print('m',m,'modes',modes,'score',math.sqrt(max(val,0.)),'cuts',len(cuts),flush=True)
        dual.append(dict(modes=list(modes),cuts=cuts))
        if val>best:
            best=val
            primal=dict(modes=list(modes),weights=[max(1,round(float(x)*1e14)) for x in w])
    u=upper(m,dual,roots(n,d,left),d)
    den=10**digits
    lo=math.floor(math.sqrt(best)*den)-1
    hi=math.ceil(math.sqrt(float(u))*den)+1
    r=dict(format='bw-cyclic-v1',m=m,lo=lo,hi=hi,den=den,scale=d,left=left,primal=primal,dual=dual)
    print(verify(r),flush=True)
    write(path,r)
    return r


def realize(record):
    m=record['m']
    angles=np.arange(2*m-1)*2*np.pi/(2*m-1)
    w=record['primal']['weights']
    cols=[]
    for k,v in zip(record['primal']['modes'],w,strict=True):
        cols.append(math.sqrt(v/sum(w))*np.cos(k*angles))
        if k:
            cols.append(math.sqrt(v/sum(w))*np.sin(k*angles))
    return np.column_stack(cols)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('dimensions',type=int,nargs='+')
    p.add_argument('--dir',type=Path,default=Path('cyclic'))
    p.add_argument('--digits',type=int,default=7)
    args=p.parse_args()
    for dim in args.dimensions:
        propose(dim,args.dir,args.digits)
