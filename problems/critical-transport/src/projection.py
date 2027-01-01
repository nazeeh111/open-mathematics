"""Relative-entropy projection onto the trivalent complex boundary sum rules."""
from collections import defaultdict
import math,numpy as np
from scipy.sparse import coo_matrix,eye
from scipy.sparse.linalg import splu
from scipy.linalg import solve
from itertools import combinations
from math import sqrt

def lattice(shape,r):
    # Equilateral lattice coordinates. Exposed oriented edges are ordered CCW.
    def z(p):return complex(p[0]+.5*p[1],p[1]*math.sqrt(3)/2)
    def inside(i,j):
        if shape=='tri':return min(i,j)>=0 and i+j<=r
        if shape=='hex':return max(abs(i),abs(j),abs(i+j))<=r
        if shape=='skew':return -r<=i<=r and -r<=j<=r and 1-r<=i+j<=r-1
        if shape=='ramp':return 0<=j<=r and i>=0 and i+j<=2*r
        raise ValueError(shape)
    faces={}; edges=defaultdict(list)
    for j in range(-2*r,2*r+1):
        for i in range(-2*r,2*r+1):
            for f in (((i,j),(i+1,j),(i,j+1)),((i+1,j),(i+1,j+1),(i,j+1))):
                if not all(inside(*p) for p in f): continue
                v=len(faces); faces[v]=f
                for a,b in zip(f,f[1:]+f[:1]):
                    edges[tuple(sorted((a,b)))].append((v,a,b))
    center=np.array([sum(map(z,f))/3 for f in faces.values()])
    g=[[] for _ in faces]; border={}
    for arr in edges.values():
        if len(arr)==2:
            v,w=arr[0][0],arr[1][0]
            g[v].append(w);g[w].append(v)
        else:
            v,a,b=arr[0]
            border[a]=(b,v)
    a=min(border,key=lambda p:(p[1],p[0]));initial=a
    marks=[]; tangents=[]
    for _ in range(len(border)):
        b,v=border[a];marks.append(v);tangents.append(z(b)-z(a));a=b
    assert a==initial
    theta=np.unwrap(np.angle(tangents))
    assert np.min(np.diff(theta))>-1.e-12
    assert np.max(np.diff(theta))<math.pi
    return g,center,np.asarray(marks),np.asarray(tangents),theta

def observables(graph):
    g,z,m,tangent,theta=graph
    s,t=np.triu_indices(len(m),1)
    x=1/math.sqrt(3)
    # Surface spins from the nonbacktracking complex resolvent with exterior rays.
    tab={(u,v):i for i,(u,v) in enumerate((u,v) for u in range(len(g)) for v in g[u])}
    P=len(tab);b=len(m)
    rhs=np.zeros((P,b),complex);starts=np.zeros((b,P),complex)
    def rot(u,v):return (v/u/abs(v/u))**.5
    R=[];C=[];V=[]
    for (u,v),i in tab.items():
        for w in g[v]:
            if w!=u:
                R.append(i);C.append(tab[v,w]);V.append(x*rot(z[v]-z[u],z[w]-z[v]))
    mid=eye(P,format='csc',dtype=complex)-coo_matrix((V,(R,C)),shape=(P,P)).tocsc()
    for k,v in enumerate(m):
        for u in g[v]:
            rhs[tab[u,v],k]=rot(z[v]-z[u],-1j*tangent[k])
            starts[k,tab[v,u]]=x*rot(1j*tangent[k],z[u]-z[v])
    sol=splu(mid).solve(rhs)
    I=abs(starts@sol)
    I[m[:,None]==m[None,:]]=1.
    assert np.max(abs(I-I.T))<1e-11
    i,j=zip(*tab.keys())
    A=3*eye(len(g),format='csc')-coo_matrix((np.ones(P),(i,j)),shape=(len(g),len(g))).tocsc()
    W=splu(A).solve(np.eye(len(g))[:,m])[m,:]
    # Each quantity includes the two exterior half-edge factors.
    return W[s,t],x*I[s,t]

def constraints(graph):
    *_,angles=graph
    b=len(angles)
    s,t=np.triu_indices(b,1)
    phase=3/8*(angles[t]-angles[s]-math.pi)
    c=np.cos(phase)
    assert np.min(c)>.38
    Y=np.zeros((2*b,len(s)))
    ids=np.arange(len(s))
    Y[s,ids]=Y[t,ids]=1
    Y[b+s,ids]=np.tan(phase)
    Y[b+t,ids]=-np.tan(phase)
    return Y[:-1],np.r_[np.ones(b),np.zeros(b-1)],c
def fit(graph,T):
    A,b,c=constraints(graph)
    v=c*T
    initial=v
    u=np.zeros(len(b))
    for _ in range(60):
        res=A@v-b
        if np.max(abs(res))<4e-13:break
        H=(A*v)@A.T
        du=solve(H,res,assume_a='pos')
        scale=1.
        while scale>1.e-8:
            w=initial*np.exp(A.T@(u-scale*du))
            if np.linalg.norm(A@w-b)<np.linalg.norm(res):break
            scale*=.5
        else:raise ArithmeticError('failed projection')
        u-=scale*du;v=w
    assert np.max(abs(A@v-b))<1.e-11
    return v/c
def proxies(graph):
    W,I=observables(graph)
    return {'walk':W**.625,'spin':I**1.25,'mixture':W**.25*I**.75}
def divergence(p,q):
    return float(np.sum(p*np.log(p/q)-p+q))
def test_triangle():
    from angles import read
    for (r,n),(base,left) in read().items():
        if n or r<4:continue
        graph=lattice('tri',r)
        b=3*r
        Z=np.zeros((b,b))
        for k in range(3):
            p=np.arange(r)+k*r
            q=(p+r)%b
            Z[np.ix_(p,p)]=base
            Z[np.ix_(p,q)]=left[::-1]
            Z[np.ix_(q,p)]=left[::-1].T
        a,y,c=constraints(graph)
        truth=Z[np.triu_indices(b,1)]
        assert np.max(abs(a@(c*truth)-y))<1e-12
        if r not in (4,7,10,13,17):continue
        for name,v in proxies(graph).items():
            fitv=fit(graph,v)
            def errors(u):return [max(abs(np.log(u/truth))),np.mean(np.log(u/truth)**2)**.5,divergence(c*truth,c*u)]
            print(r,name,*[f'{t:.6g}' for t in errors(v)+errors(fitv)])
if __name__=='__main__':test_triangle()
