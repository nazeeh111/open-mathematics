"""Boundary angular response, evaluated against the polygon map, walk and spin."""
import sys,csv,math
import numpy as np
from scipy.special import beta,betaincinv
from scipy.linalg import solve
from scipy.optimize import minimize_scalar
from collections import defaultdict
def read(path='results/triangle.csv'):
    t={}
    for r in csv.DictReader(open(path)):
        m,n,s,u=int(r["m"]),float(r["n"]),int(r["s"]),int(r["t"])
        if (m,n) not in t:t[m,n]=np.zeros((2,m,m))
        t[m,n][:,s,u]=float(r['base']),float(r['left'])
    return t
def triangle(m):
    v=[(x,y) for y in range(m) for x in range(y+1,2*m-y)]
    assert len(v)==m*m
    g={a:[] for a in v}
    for (x,y),nb in g.items():
        for u in ((x-1,y),(x+1,y),(x,y+1-2*((x+y)%2))):
            if u in g:nb.append(u)
    return g,[(2*s+1,0) for s in range(m)],[(s+1,s) for s in range(m)]
def walk(m):
    g,b,l=triangle(m)
    tab={v:i for i,v in enumerate(g)}
    A=3.*np.eye(m*m)
    for v in g:
        for w in g[v]: A[tab[v],tab[w]]=-1
    bb=[tab[v] for v in b]; ll=[tab[v] for v in l]
    z=solve(A,np.eye(m*m)[:,bb],assume_a='pos').T
    base=z[:,bb]
    np.fill_diagonal(base,0)
    return np.array([base,z[:,ll]])
def kernel(m,c):
    p=(np.arange(m)+.5+c/2)/(m+c)
    u=betaincinv(1/3,1/3,p)
    d=beta(1/3,1/3)*(u*(1-u))**(2/3)
    num=d[:,None]*d[None,:]
    gap=u[:,None]-u[None,:]
    gap[np.diag_indices(m)]=np.inf
    return np.array([num/gap**2,num/(u[:,None]+u[None,:]-u[:,None]*u[None,:])**2])
def ratios(A):
    m=len(A[1])
    return A/A[1,:,m//2][None,:,None]
def err(A,B):
    m=len(A[1])
    i=np.arange(m)
    sel=(abs((i+.5)/m-.5)<=.300000001)
    valid=sel[:,None]&sel[None,:]
    which=np.array([valid&(np.abs(i[:,None]-i[None,:])>=m/4),valid])
    logdif=np.log(ratios(A)[which]/ratios(B)[which])
    n=which[0].sum()
    return float(max(abs(logdif))),float(np.mean(logdif**2)**.5),float(max(abs(logdif[:n]))),float(max(abs(logdif[n:]))),n,int(which[1].sum())
def h(n):return (1+3*math.acos(n/2)/math.pi)/4
def flux(A,n):
    base,L=A
    m=len(L)
    angle=math.pi*(1-h(n))
    M=L.sum(axis=1)*np.exp(1j*angle/3)+L[::-1].sum(axis=1)*np.exp(-1j*angle/3)
    M+=np.tril(base,-1).sum(axis=1)*np.exp(1j*angle)+np.triu(base,1).sum(axis=1)*np.exp(-1j*angle)
    return np.max(abs(M-1))
def main():
    data=read()
    assert len(data)==73
    worst=max(float(flux(A,n)) for (m,n),A in data.items())
    print('flux residual',worst,file=sys.stderr)
    assert worst<3e-13
    for (m,n),(base,L) in data.items():
        assert np.allclose(L,L.T,atol=1e-14,rtol=1e-13)
        assert np.allclose(base,base[::-1,::-1],atol=1e-14,rtol=1e-13)
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('m system predictor assumed_shift max_log rms_log max_same max_adjacent same_count adjacent_count'.split())
    for m in range(5,18):
        w=walk(m)
        for n in (0.,.5,1.,1.5,2.,-2.):
            if n!=-2 and (m,n) not in data:continue
            X=w if n==-2 else data[m,n]
            sysname='walk' if n==-2 else str(n)
            power=h(n)
            for c in (0,.5,1.):
                out.writerow([m,sysname,'continuum',c,*err(X,kernel(m,c)**power)])
            result=minimize_scalar(lambda c:err(X,kernel(m,c)**power)[1],bounds=(-.9,1.8),method='bounded')
            out.writerow([m,sysname,'postfit',float(result.x),*err(X,kernel(m,float(result.x))**power)])
            if n==0:
                out.writerow([m,sysname,'walk','',*err(X,w**.625)])
                if (m,1) in data:
                    I=data[m,1]
                    out.writerow([m,sysname,'spin','',*err(X,I**1.25)])
                    out.writerow([m,sysname,'mixed','',*err(X,w**.25*I**.75)])
if __name__=='__main__':main()
