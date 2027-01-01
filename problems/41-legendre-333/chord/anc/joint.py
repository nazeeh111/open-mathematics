"""Joint small changes. Exact coefficients of the energy after eliminating one margin."""
from itertools import product,combinations_with_replacement
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache
import sys
assert __debug__
G=[12]*37
for i in range(36):G[pow(2,i,37)]=i%12
P=[pow(2,i,37)for i in range(12)]
def norm(x):
    return sum(t*t for t in x)
def dot(u,v):return sum(a*b for a,b in zip(u,v))
def corr(x,k):return sum(x[i]*x[i-k]for i in range(37))
def delta(z):
    return [corr(z,k)-corr(z,10*k%37) for k in P]
def L(z):
    A=[[0]*13 for i in P]
    for row,k in zip(A,P):
        for i,a in enumerate(z):
            if not a:continue
            for s in [k,-k]:
                row[G[(i+s)%37]]+=a
                row[G[(i+10*s)%37]]-=a
    return [r[:12]for r in A]
@lru_cache(None)
def inv(z):
    A=L(z)
    for i,r in enumerate(A):r.extend(int(i==j)for j in range(12))
    for i in range(12):
        j=next(j for j in range(i,12)if A[j][i])
        A[i],A[j]=A[j],A[i]
        A[i]=[F(x,A[i][i])for x in A[i]]
        for j in range(12):
            if j!=i and A[j][i]:
                A[j]=[x-A[j][i]*y for x,y in zip(A[j],A[i])]
    assert all(int(x)==x for r in A for x in r)
    return [list(map(int,r[12:]))for r in A]
def moments(x):
    return (sum(i*i*a for i,a in enumerate(x))-2*sum(i*a for i,a in enumerate(x))**2)%37
def plans():
    for k,s in product((1,2),(1,-1)):
        z=tuple(s*int(i==1)for i in range(37))
        for seq in combinations_with_replacement(range(1,37),k):
            for signs in product((1,-1),repeat=k):
                w=[0]*37
                for j,a in zip(seq,signs):w[j]+=a
                if sum(map(abs,w))!=k or w>w[:1]+w[:0:-1]:continue
                if any(sorted(w[j]+0 for j in range(1,37)if G[j]==i)[1]for i in range(12)):continue
                if (moments(z)+moments(w))%37:continue
                yield z,w
def geom(z,w,y0):
    M=inv(z);A=L(w)
    h=[a+b for a,b in zip(delta(z),delta(w))]
    S=(1-y0-36-2*sum(w))//6
    # The eleven free variables and the affine coordinate 1 come first.
    def get(b):
        d=b[-1];v=b[:-1]+[d*S-sum(b[:-1])]
        v=[x+d*((1-y0)//2)for x in v]
        r=[-d*c-dot(a,v)for a,c in zip(A,h)]
        u=[dot(m,r)for m in M]
        assert all(dot(a,u)==x for a,x in zip(L(z),r))
        x=[(u+[0])[q]+d*g for q,g in zip(G,z)]
        y=[(v+[0])[q]+d*g for q,g in zip(G,w)]
        assert d-2*sum(y)==37*d*y0
        return u,x,y
    data=[get([int(i==j) for j in range(12)])for i in range(12)]
    def inner(u,v):
        return sum(37*dot(a,b)-sum(a)*sum(b) for a,b in zip(u[1:],v[1:]))
    gram=[[inner(a,b)for a in data]for b in data]
    mat=[list(r)for r in zip(*(u for u,x,y in data))]
    assert all(5*sum(map(abs,r))<1000000 for r in mat)
    return gram,mat,S
def triangle(G):
    # Successively minimize over one real variable.
    A=[list(map(F,r))for r in G]
    order=list(range(11));rows=[]
    for i in range(11):
        j=min(order,key=lambda j:A[j][j])
        order.remove(j)
        d=A[j][j];assert d>0
        rows.append((j,d,[a/d for a in A[j]]))
        A=[[A[u][v]-A[u][j]*A[j][v]/d for v in range(12)]for u in range(12)]
    assert A[11][11]>=0
    assert all(sum(d*r[u]*r[v] for j,d,r in rows)+A[u][v]==G[u][v]for u in range(12)for v in range(12))
    D=1<<16
    def rounded(d,r):
        g=d*r*r*D**2
        e=isqrt(g.numerator//g.denominator)
        return e if r>=0 else -e
    out=[]
    for j,d,r in rows[::-1]:
        row=[rounded(d,x)for x in r]
        assert row[j]>0 and sum(map(abs,row))*5<2**31
        out.extend([j,*row])
    return out
def tasks(index,zw):
    z,w=zw
    for y0 in range(-9,10,2):
        if (1-y0-36-2*sum(w))%6:continue
        G,A,S=geom(z,w,y0)
        yield [index,*z,*w,y0,S,*(a for r in A for a in r),*triangle(G)]
if __name__=='__main__':
    for i,zw in enumerate(plans()):
        if len(sys.argv)>1 and not int(sys.argv[1])<=i<int(sys.argv[2]):continue
        for line in tasks(i,zw):print(*line)
