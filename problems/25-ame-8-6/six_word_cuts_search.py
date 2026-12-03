"""Explore the 36-by-27 isometry using sparse triple error contractions."""
from argparse import ArgumentParser
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix
from six_word_cuts import grouped


def kernel():
    indices,cols,values,cut=[],[],[],[]
    roots=np.exp(np.arange(6)*2j*np.pi/6)
    for k,(_,s,groups) in enumerate(grouped()):
        for entries in groups:
            ix=len(cut)
            cut.append(k)
            for i,j,p in entries:
                indices.append(ix)
                cols.append(i*27+j)
                values.append(roots[p]*np.sqrt(6*s)/27)
    g=csr_matrix((values,(indices,cols)),shape=(len(cut),729))
    return g,g.conj().T.tocsr(),np.array(cut)


def objective(U,frame,t):
    g,back,labels=frame
    y=U.reshape(27,6,6)
    big=y.reshape(162,6)
    words=(big@big.conj().T).reshape(27,6,27,6).transpose(0,2,1,3).reshape(729,36)
    z=g @ words
    r=np.bincount(labels,weights=np.einsum('ij,ij->i',z.conj(),z).real)-1
    w=np.exp(t*(r-r.max()))
    w/=sum(w)
    val=r.max()+np.log(sum(np.exp(t*(r-r.max())))/20)/t
    op=(back @ (z*w[labels,None])).reshape(27,27,6,6).transpose(0,2,1,3).reshape(162,162)
    grad=(4*op@big).reshape(27,36)
    return val,r,grad


def tangent(U,g):
    # Row frame UU*=I27.
    a=g@U.conj().T
    return g-0.5*(a+a.conj().T)@U


def retract(y):
    q,r=np.linalg.qr(y.conj().T)
    return (q*(np.diag(r)/abs(np.diag(r)))).conj().T


def main():
    p=ArgumentParser();p.add_argument('--steps',type=int,default=250);p.add_argument('--seed',type=int,default=25)
    p.add_argument('--temp',type=float,default=26);p.add_argument('--load');p.add_argument('--save')
    args=p.parse_args()
    f=kernel();r=np.random.default_rng(args.seed)
    U=np.load(args.load) if args.load else retract(r.normal(size=(27,36))+1j*r.normal(size=(27,36)))
    val,errs,g=objective(U,f,args.temp)
    b=np.zeros_like(U);b[2,3]=1e-6j
    num=(objective(U+b,f,args.temp)[0]-objective(U-b,f,args.temp)[0])/(2e-6)
    assert abs(num-g[2,3].imag)<1e-5,(num,g[2,3])
    g=tangent(U,g);d=-g; eta=1
    for i in range(args.steps+1):
        if i%25==0 or i==args.steps:print(i, val,errs.min(),errs.max(),flush=True)
        if i==args.steps:break
        slope=np.vdot(g,d).real
        if slope>=0:d=-g;slope=-np.vdot(g,g).real
        a=eta
        while a>1e-11:
            y=retract(U+a*d);nv,er,ng=objective(y,f,args.temp)
            if nv<val+1e-4*a*slope:break
            a*=.5
        else:break
        ng=tangent(y,ng)
        beta=max(0,np.vdot(ng,ng-tangent(y,g)).real/np.vdot(g,g).real)
        d=-ng+(beta if i%40!=39 else 0)*tangent(y,d)
        U,g,val,errs=y,ng,nv,er;eta=min(1e3,1.4*a)
    if args.save:np.save(args.save,U)


if __name__=='__main__':main()
