"""Exact graph tests, using two independent ways to obtain the covariance.
All matrices C below are three times covariance for generators on [-1,1].
Only integer arithmetic and rational division are used.
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

def zero(n):
    return [[0] * n for i in range(n)]

def weights(n,edges):
    w=zero(n)
    for i,j,c in edges:
        assert i!=j and c>0
        w[i][j]+=c
        w[j][i]+=c
    return w

def quadratic(a,y):
    return sum(yi*yj*entry for yi,row in zip(y,a) for yj,entry in zip(y,row))

def det(a):
    if not a:
        return 1
    b=[row[:] for row in a]
    sign=prev=1
    n=len(b)
    for i in range(n-1):
        if b[i][i]==0:
            k=next((k for k in range(i+1,n) if b[k][i]),None)
            if k is None: return 0
            b[k],b[i]=b[i],b[k]
            sign=-sign
        for j in range(i+1,n):
            for l in range(i+1,n):
                val=b[j][l]*b[i][i]-b[j][i]*b[i][l]
                b[j][l],rr=divmod(val,prev)
                assert rr==0
        prev=b[i][i]
    return sign*b[-1][-1]

def minor(a):
    return [r[:-1] for r in a[:-1]]

def lap(w):
    return [[sum(row) if i==j else -v for j,v in enumerate(row)] for i,row in enumerate(w)]

def multiply(a,b):
    return [[sum(x*y for x,y in zip(row,col))for col in zip(*b)]for row in a]

def mass(edges,w,d):
    """Product of edge weights and first variation in direction d."""
    value,tangent=1,0
    for i,j in edges:
        a=w[i][j]
        value,tangent=value*a,tangent*a+value*d[i][j]
    return value,tangent

def add(a,b,scale=1):
    for i,row in enumerate(b):
        for j,x in enumerate(row):a[i][j]+=scale*x

def connected(w,d):
    """Enumerate connected mappings. Record the first cycle vertex from each start."""
    n=len(w)
    H,J=zero(n),zero(n)
    opts=[[j for j in range(n) if row[j]] for row in w]
    assert all(not d[i][j] or w[i][j] for i in range(n) for j in range(n))
    U=N=0
    for f in product(*opts):
        seen=set()
        v=0
        while v not in seen:
            seen.add(v)
            v=f[v]
        entry=[None]*n
        while entry[v] is None:
            entry[v]=v
            v=f[v]
        for i in range(n):
            p=i
            for step in range(n):
                if entry[p] is not None:break
                p=f[p]
            if entry[p] is None:break
            entry[i]=entry[p]
        else:
            N+=1
            wt,dt=mass(enumerate(f),w,d)
            U+=wt
            for i,j in enumerate(entry):
                H[i][j]+=wt
                J[i][j]+=dt
    assert all(sum(row)==U for row in H)
    L=lap(w)
    Q=multiply(L,H)
    D=multiply(L,J)
    add(D,multiply(lap(d),H))
    return Q,D,H,U,N

def tiles(w,d):
    """Use an upper tiling with distinct powers of three as edge heights.
    This computation does not use the formula for the cycle entrance law.
    """
    n=len(w)
    e=[(i,j) for i in range(n)for j in range(i+1,n) if w[i][j]]
    h=[3**k for k in range(len(e))]
    V=T=N=0
    A,B=zero(n),zero(n)
    for tree in combinations(range(len(e)),n-1):
        adj=[[] for _ in w]
        for k in tree:
            i,j=e[k]
            adj[i].append((j,-h[k]))
            adj[j].append((i,h[k]))
        queue=[0]
        p=[None]*n
        p[0]=0
        for i in queue:
            for j,step in adj[i]:
                if p[j] is None:
                    p[j]=p[i]+step
                    queue.append(j)
        if len(queue)!=n:continue
        N+=1
        wt,dt=mass((e[k] for k in tree),w,d)
        V+=wt
        T+=dt
        z=[0]*n
        dz=[0]*n
        for k,(i,j) in enumerate(e):
            a,b=w[i][j],d[i][j]
            if k in tree:
                for r,s,c in ((i,i,1),(j,j,1),(i,j,-1),(j,i,-1)):
                    A[r][s]+=c*wt*a*a
                    B[r][s]+=c*(dt*a*a+2*wt*a*b)
            else:
                residual=h[k]-p[i]+p[j]
                assert residual
                c=1 if residual>0 else -1
                z[i]+=c*a
                z[j]-=c*a
                dz[i]+=c*b
                dz[j]-=c*b
        for i,j in product(range(n),repeat=2):
            A[i][j]+=3*wt*z[i]*z[j]
            B[i][j]+=3*(dt*z[i]*z[j]+wt*(dz[i]*z[j]+z[i]*dz[j]))
    return A,B,V,T,N

def verify(w,d=None,label=''):
    n=len(w)
    if d is None:d=zero(n)
    A,B,V,T,bases=tiles(w,d)
    Q,D,H,U,cycles=connected(w,d)
    assert A==Q and B==D
    assert V==det(minor(lap(w)))>0
    assert all(A[i][j]==A[j][i] for i in range(n) for j in range(n))
    U0=det([[H[i][j]-H[-1][j] for j in range(n-1)]for i in range(n-1)])
    assert det(H)==U*U0
    assert det(minor(A))==V*U0
    assert 0<U0<=V**n
    print(label, 'vertices',n,'trees',bases,'connected maps',cycles,'tree sum',V)
    return A,B,V,T

def derivative():
    n=6
    heavy=[(0,3),(1,2),(1,3),(1,4),(2,5),(3,5),(4,5)]
    w=weights(n,[(i,j,16 if (i,j) in heavy else 1)for i,j in combinations(range(n),2)])
    x=[1,-2,-3,2,-3,5]
    y=[0,1,0,1,0,0]
    d=[[-a*b if i!=j else 0 for j,b in enumerate(x)]for i,a in enumerate(x)]
    assert sum(x)==0 and sum(a*b for a,b in zip(x,y))==0
    assert lap(d)==[[a*b for a in x]for b in x]
    A,B,V,T=verify(w,d,'rank one')
    r=F(V*quadratic(B,y)-T*quadratic(A,y),V*V)
    print('derivative of 3 Var',r)
    assert r<0
    return r

def split(k=20,t=1):
    n=7
    base=[(i,j,k) for i in (0,4) for j in (1,2,3)]
    extra=[(2,5,1),(4,5,2),(0,6,1),(1,6,2),(3,6,2)]
    joined=[(5,6,t)] if t else []
    w=weights(n,base+extra+joined)
    contracted=weights(n-1,base+[(i,5,a) for i,j,a in extra])
    y=[3,0,3,0,0,1,1]
    A,_,V,_=verify(w,label='split')
    C,_,U,_=verify(contracted,label='identified')
    q,r=F(quadratic(A,y),V),F(quadratic(C,y[:-1]),U)
    print('3 Var before projection',q,'uniform on image',r,'difference',r-q)
    assert r<q
    return q,r

if __name__=='__main__':
    derivative()
    split()
