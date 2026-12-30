"""Nonconstant orbit sums. Build the auxiliary cubic equations from 333-bit words."""
from pathlib import Path
from hashlib import sha256
from itertools import product,combinations_with_replacement
from collections import Counter
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor,as_completed
import os,sys,argparse,time,subprocess
import lift
if not __debug__:raise RuntimeError('Enable assertions.')
ROOT=Path(__file__).resolve().parent
H=[1,2,3,4,5,6,7,8,9,13,14,15,16,17,18,25,26,27,37]
assert {u*h%111 for h in H for u in [1,-1,10,-10,100,-100]}==set(range(1,111))
G=[10*j%333 for j in H]
GG=[10*j%333 for j in G]
def L(v,H):
    return [(lift.lag(v[0],s+111)+lift.lag(v[1],s+111)-lift.lag(v[0],s)-lift.lag(v[1],s))//4%3 for s in H]
def E(v,H):
    return lift.residues(v,H)
def diff(a,b):return [(u-v)%3 for u,v in zip(a,b)]
def plus(a,b):return [(u+v)%3 for u,v in zip(a,b)]
def tr(v):return plus(plus(E(v,H),E(v,G)),E(v,GG))
def add(a,b,k):return [(u+k*v)%3 for u,v in zip(a,b)]
def dot(a,b):return sum(x*y for x,y in zip(a,b))%3
def eye(n,j):return [int(j==k)for k in range(n)]

class Model:
    def __init__(self,idx,sparse):
        A,B=self.pair=lift.words()[idx]
        P=lift.Problem(self.pair)
        self.extra=P.fixed
        self.center=P.center
        self.other=P.other
        self.m=m=P.m
        self.index=idx
        assert max(map(abs,sparse))<=m and len({abs(k)for k in sparse})==len(sparse)
        self.S=[int(i in sparse)+2*int(-i in sparse) for i in range(1,m+1)]
        self.labels=[];self.blocks=[]
        for u,V in enumerate((A,B)):
            free={i for i in range(1,111)if i%37 and abs(V[i])==1}
            while free:
                J=lift.orbit(min(free))
                assert set(J)<=free
                free.difference_update(J)
                if not u:
                    assert {111-i for i in J}<=free
                    free.difference_update(111-i for i in J)
                z=self.S[len(self.labels)]
                self.labels.append((u,J[0]))
                def part(j,d):return lift.put(V,j,d)+(0 if u else lift.put(V,111-j,-d%3))
                table=[sum(part(j,(g*(c+h*p+(h==2)*z))%3)for h,j in enumerate(J))
                       for g in (1,-1) for p in range(3) for c in range(3)]
                self.blocks.append((u,table))
        assert m==len(self.blocks)
        self.anchor=next(i for i,v in enumerate(self.S)if v)
        self.flags=[(g,t)for g in (1,-1)for t in (1,-1)]
        self.zero=[0]*m
        z=self.zero
        self.mid=[]
        for g,t in self.flags:
            opts=[d for d in range(3)if not L(self.signs(z,z,g,t,d),[37])[0]]
            assert len(opts)==1
            self.mid.append((g,t,opts[0]))
        def mid(p):
            v=self.signs(p,z,*self.mid[0])
            a=L(v,H)
            b=L(v,G)
            return diff(b,a)[:18]+[p[self.anchor]]
        self.p0,self.dirs,pivots,raw=lift.linear(mid,m)
        assert len(pivots)==19
        self.n=len(self.dirs)
        def top(c):
            v=self.signs(self.p0,c,*self.mid[0])
            return self.first(v)
        # Right inverse of the fixed coefficient matrix for the offsets.
        rhs=top(z)
        R=[diff(top(eye(m,j)),rhs)for j in range(m)]
        M=[list(r)+eye(37,i) for i,r in enumerate(zip(*R))]
        piv=[];free=[]
        for j in range(m):
            i=len(piv)
            h=next((k for k in range(i,37)if M[k][j]),None)
            if h is None:free.append(j);continue
            w=[x*M[h][j]%3 for x in M[h]]
            M[h],M[i]=M[i],w
            for k in range(37):
                if k!=i and M[k][j]:M[k]=add(M[k],w,-M[k][j])
            piv.append(j)
        assert len(piv)==37
        self.inv=[([0]*37 if j in free else [-t%3 for t in M[piv.index(j)][m:]])for j in range(m)]
        self.lib=[]
        for h in free:
            a=[0]*m;a[h]=1
            for k,j in enumerate(piv):a[j]=-M[k][h]%3
            self.lib.append(a)
        self.k=len(free)
    def signs(self,p,c,g,t,d):
        v=self.extra[:];v[0]|=self.center[t%3]|self.other[d]
        j=0 if g==1 else 9
        for r,(b,T) in enumerate(self.blocks):
            v[b]|=T[j+3*p[r]+c[r]]
        return v
    def first(self,v):return L(v,H)[:18]+tr(v)[:18]+E(v,[37])
    def lift(self,x,k=0,u=None,strict=False):
        p=lift.value(self.p0,self.dirs,x)
        params=self.mid[k]
        y=self.first(self.signs(p,self.zero,*params))
        # Scaling the noncentral depths by g scales the linear coefficient
        # rows by g. In the quadratic rows the coefficient is scaled by g^2.
        y[:18]=[params[0]*u%3 for u in y[:18]]
        c=[dot(r,y)for r in self.inv]
        if u is not None:c=lift.value(c,self.lib,u)
        v=self.signs(p,c,*params)
        if strict:
            assert not any(self.first(v)),(k,u,self.first(v))
            assert not any(L(v,H)+L(v,G)+L(v,GG))
            assert p[self.anchor]==0
        return diff(E(v,G),E(v,H))[:18],v

def samples(n,d):
    yield (),[0]*n
    for r in range(1,d+1):
        for s in combinations_with_replacement(range(n),r):
            if r>=3 and s[-1]==s[0]:continue
            x=[0]*n
            for j in s:x[j]+=1
            yield s,x
def interpolate(f,n,d):
    # Newton coefficients using x and binom(x,2).
    vals={}
    for s,x in samples(n,d):
        a=f(x)
        for mask in range((1<<len(s))-1):
            J=tuple(j for l,j in enumerate(s)if mask>>l&1)
            a=add(a,vals[J],-1)
        vals[s]=a
    return vals
def at(v,x):
    a=[0]*18
    for s,row in v.items():
        f=1
        for j in set(s):f*=x[j]if s.count(j)==1 else int(x[j]==2)
        if f:a=add(a,row,f)
    return a
def table(M):
    def cubic(x):return M.lift(x)[0]
    pol=interpolate(cubic,M.n,3)
    def offsets(x):
        h=cubic(x)
        return [t for i in range(M.k) for t in diff(M.lift(x,0,eye(M.k,i))[0],h)]+[
            t for j in range(1,4)for t in diff(M.lift(x,j)[0],h)]
    corrections=interpolate(offsets,M.n,1)
    # Compare the polynomial to actual integer correlations at non-sparse arguments.
    import random
    rng=random.Random(333)
    for _ in range(16):
        x=[rng.randrange(3)for j in range(M.n)]
        a=at(pol,x)
        u=[rng.randrange(3)for j in range(M.k)]
        k=rng.randrange(4)
        for l,d in enumerate(u+[int(k==i)for i in range(1,4)]):
            if d:
                q={s:v[18*l:18*(l+1)] for s,v in corrections.items()}
                a=add(a,at(q,x),d)
        assert a==M.lift(x,k,u,True)[0],(M.index,x,k,u,a,M.lift(x,k,u)[0])
    out=[str(M.n)+' '+str(M.k)]
    for v in (pol,corrections):
        out.append(str(len(v)))
        for key,a in v.items():out.append(' '.join(map(str,(len(key),*key,*a))))
    return ('\n'.join(out)+'\nend\n').encode()

# An entry i means the i-th orbit has sum 1, and -i means it has sum -1.
CASES=[
    (0,(15,25,28,33,-36,38)),
    (1,(1,-5,7,-21,28)),
    (1,(15,-17,-18,-19,22,25,-26,-27)),
    (0,(4,-7,-10,21,38,-39)),
    (0,(16,21,22,24,25,28,29,35,-39)),
]
