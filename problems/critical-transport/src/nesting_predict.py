"""Dual magnet and walk predictions. Does not import the loop contraction."""
import csv,sys,cmath,math
import numpy as np
from scipy.sparse import eye,coo_matrix
from scipy.sparse.linalg import splu
from geometry import graph as ga
from holdout import graph as gb
SHAPES=('full','L','U','wall','twowalls')
def geometry(k,case):return (ga if case in ('full','L','U') else gb)(k,case)[0]
def center(k):return 2*k,2*k-1
def xy(k):
    d=max(1,k//2)
    return (2*k-2*d,2*k-1),(2*k+2*d-2,2*k-1)
def triangular(g,z,other=None):
    faces={(x,y) for x,y in g if (x+y)%2==1 and all((x+i,y+j) in g for i in (-1,0,1) for j in (0,1))}
    total=sum(map(len,g.values()))//2-len(g)+1
    assert len(faces)==total,(len(faces),total)
    ids={p:i for i,p in enumerate(sorted(faces))}
    assert z in ids
    i,j=zip(*((ids[x,y],ids[x+u,y+v]) for x,y in ids for u,v in ((-2,0),(2,0),(-1,1),(1,1),(-1,-1),(1,-1)) if (x+u,y+v) in ids))
    N=len(ids)
    R=eye(N,format='csc')-coo_matrix((np.full(len(i),1/6),(i,j)),shape=(N,N)).tocsc()
    lu=splu(R)
    def G(a,b):
        rhs=np.zeros(N);rhs[ids[a]]=1.
        v=lu.solve(rhs)
        assert max(abs(R@v-rhs))<1.e-12
        return v[ids[b]]
    return G(z,z),G(*other) if other else 0.
def magnet(g,z):
    es={(u,v):i for i,(u,v) in enumerate((u,v) for u in g for v in g[u])}
    def mid(p):
        x,y=p
        return complex(math.sqrt(3)*x/2,1.5*y+(-1)**(x+y)/4)
    def seam(v,w):
        return v[0]==w[0] and v[0]<z[0] and min(v[1],w[1])==z[1]
    def phase(a,b):
        return (b/a/abs(b/a))**.5
    it=[(i,es[v,w],phase(mid(v)-mid(u),mid(w)-mid(v))/math.sqrt(3),-1 if seam(v,w) else 1)
        for (u,v),i in es.items() for w in g[v] if w!=u]
    i,j,d,sign=zip(*it)
    def vac(s):
        n=len(es)
        K=eye(n,format='csc')-coo_matrix((np.asarray(d)*s,(i,j)),shape=(n,n)).tocsc()
        return .5*np.log(abs(splu(K).U.diagonal())).sum()
    return math.exp(vac(np.array(sign))-vac(1.))
def theory(n,u):
    th=math.acos(n/2);kappa=4/(1+th/math.pi)
    return kappa/(8*math.pi**2)*(math.acos(n*u/2)**2-th**2)
def rate(n):
    th=math.acos(n/2);kappa=4/(1+th/math.pi)
    return kappa*n/(8*math.pi**2)*(th/math.sin(th) if th else 1.)
def main():
    out=csv.writer(sys.stdout,lineterminator='\n')
    out.writerow('k case n diagonal magnet walk_loss spin_loss mean_w mean_i void_w void_i half_w half_i common_w'.split())
    for k in range(3,9):
        for shape in SHAPES:
            g=geometry(k,shape)
            D,F=triangular(g,center(k),xy(k) if shape=='full' else None)
            m=magnet(g,center(k))
            if shape=='full':D0,m0=D,m
            w=(D0-D)*math.pi/math.sqrt(3);a=8*math.log(m/m0)
            assert min(w,a)>=-1.e-10
            for n in (.5,1.,1.5,2.):
                out.writerow([k,shape,n,D,m,w,a,rate(n)*w,rate(n)*a,
                              *[math.exp(theory(n,u)*h) for u in (0,.5) for h in (w,a)],
                              F/(math.pi*math.sqrt(3)) if n==2 and shape=='full' else ''])
            sys.stdout.flush()
if __name__=='__main__':main()
