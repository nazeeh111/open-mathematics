"""Exhaust integer heights on true honeycomb stars, independently trace enclosing loops,
and test the projected cubic identity with integer arithmetic.
"""
from collections import Counter,defaultdict
from itertools import product
import json,math
import numpy as np
def check(even):
    even=sorted(even);n=len(even);index={v:i for i,v in enumerate(even)}
    def corners(w):
        x,y=w;return ((x,y),(x+1,y),(x,y+1))
    def stars(v):
        x,y=v;return ((x,y),(x-1,y),(x,y-1))
    odd=sorted(set(j for v in even for j in stars(v)))
    nbr=[sorted(set(u for j in stars(v) for u in corners(j))-{v}) for v in even]
    # All bounded connected examples tested here have only one possible interior layer.
    assert all(len(b)==6 for b in nbr)
    assert all(any(w not in index or any(q not in index for q in nbr[index[w]]) for w in b) for b in nbr)
    Aloc=np.array([[int(w in b) for w in even] for b in nbr],dtype=np.int64)
    K6=6*np.eye(n,dtype=np.int64)-Aloc
    counts=Counter()
    flat=np.zeros(n,dtype=np.int64)
    cov=np.zeros((n,n),dtype=np.int64);p3=cov.copy()
    direct=cov.copy()
    # Represent contours by oriented-change edges, glue at triangle faces.
    def both(h):
        change={tuple(sorted((v,w))) for v,b in zip(even,nbr) for w in b if h[v]!=h.get(w,0)}
        by=defaultdict(list)
        for v,w in change:
            x,y=v;r,s=w
            for t in set([(x+1,y),(x,y+1),(x-1,y),(x,y-1),(x+1,y-1),(x-1,y+1)]) & set([(r+1,s),(r,s+1),(r-1,s),(r,s-1),(r+1,s-1),(r-1,s+1)]):
                by[tuple(sorted((v,w,t)))].append((v,w))
        adj=defaultdict(list)
        for b in by.values():
            assert len(b)==2
            u,v=b;adj[u].append(v);adj[v].append(u)
        out=np.zeros((n,n),dtype=np.int64)
        while change:
            todo=[next(iter(change))];comp=set()
            while todo:
                v=todo.pop()
                if v in comp:continue
                comp.add(v);change.remove(v);todo.extend(adj[v])
            inside=[sum(int(v[1]==w[1]==y and v[0]>=x) for v,w in comp)%2 for x,y in even]
            out+=np.outer(inside,inside)
        return out
    assign=[range(-2,3) if all(x in index for x in neighbors) else range(-1,2) for neighbors in nbr]
    ii={v:j for j,v in enumerate(odd)}
    mat=np.array([[ii[s] for s in stars(v)] for v in even])
    allH=[];allP=[];allI=[]
    for row in product(*assign):
        h=dict(zip(even,row));H=2*np.array(row,dtype=np.int64)
        cornersH=np.array([[2*h.get(u,0) for u in corners(w)] for w in odd])
        lo=cornersH.min(1);hi=cornersH.max(1)
        if max(hi-lo)>2:continue
        choices=[(a-1,a+1) if a==b else (a+1,) for a,b in zip(lo,hi)]
        J=np.array(list(product(*choices)),dtype=np.int64)
        de=J[:,mat]-H[None,:,None]
        do=cornersH[None,:,:]-J[:,:,None]
        assert (abs(de)==1).all() and (abs(do)==1).all()
        counts['extended']+=len(J);counts['orientations']+=1
        P=de.prod(2);Q=do.prod(2)
        I=(abs(de.sum(2))==3).astype(np.int64)
        E=3*P+Q[:,mat].sum(2)
        flat+=I.sum(0)
        cov+=len(J)*np.outer(row,row)
        p3+=np.outer(E.sum(0),H)
        direct+=len(J)*both(h)
        allH.append(np.tile(row,(len(J),1)));allP.append(E);allI.append(I)
    assert np.array_equal(cov,direct)
    assert np.array_equal(4*K6@cov,12*np.diag(flat)+p3)
    z=counts['extended'];f=np.arange(1,n+1)/n
    u=3*np.linalg.solve(K6,f)
    v=2*f@u/(math.pi*math.sqrt(3))
    X=np.concatenate(allH)@f
    R=np.concatenate(allP)@u/6.
    I=np.concatenate(allI)
    T=I@(u*f)
    b=float(abs(u)@abs(f)**3)
    worst=0.
    for t in (.1,.5,1.,-1.):
        A=np.exp(1j*t*X)
        # Exact differential identity for each frequency and bounded residual.
        err=1j*(X-R)@A+2*(I@(u*np.tan(t*f/2)))@A
        worst=max(worst,abs(err)/z)
        D=1j*(R@A)-t*((T-v)@A)
        assert abs(1j*(X@A)+v*t*A.sum()-D)<=z*b*abs(t)**3+1e-10
    assert worst<1.e-12
    return dict(sites=even,stars=len(odd),**counts,coincidence=True,nonzero_correction=bool(p3.any()),
                moment_numerator=cov.tolist(),cubic_numerator=p3.tolist(),flat_counts=flat.tolist(),wave_error=float(worst))
if __name__=='__main__':
    V=[(0,0),(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
    print(json.dumps([check(V[:i]) for i in (1,2,3,5,7)],indent=2))
