"""Independent incidence, volume, support and separation certificates."""
from collections import Counter, defaultdict
from itertools import combinations
from functools import lru_cache
from math import prod
from fractions import Fraction


def volume(a,b,c,d):
    # Six times the Euclidean volume, scaled by all homogeneous weights.
    x,y,z=((r[0]*a[3]-a[0]*r[3],r[1]*a[3]-a[1]*r[3],r[2]*a[3]-a[2]*r[3]) for r in (b,c,d))
    n=(x[0]*(y[1]*z[2]-y[2]*z[1])
       +x[1]*(y[2]*z[0]-y[0]*z[2])
       +x[2]*(y[0]*z[1]-y[1]*z[0]))
    assert n%(a[3]*a[3])==0
    return n//(a[3]*a[3])


def parity(seq):
    return (-1)**sum(i>j for i,j in combinations(seq,2))


class Audit:
    def __init__(self,P):
        assert __debug__
        assert all(len(p)==4 and p[3]>0 and all(type(z)==int for z in p)
                   for p in P.values())
        self.P=P
        self.cache={}
        self.pairs=0
        self.support=set()
        self.facets=set()
        self.count=Counter()
        for f in combinations(sorted(P),3):
            points=self.plane(f)
            if min(points.values())<0<max(points.values()):
                continue
            assert any(points.values()), ("flat hull",f)
            face=frozenset(i for i,u in points.items() if not u)
            self.facets.add(face)
            self.support.add(f)
        assert self.facets
        for i in P:
            assert set.intersection(*(set(f) for f in self.facets if i in f))=={i}
        self.deg={i:0 for i in P}
        self.V=0
        origin=min(P)
        # Cone over a canonical fan of each supporting polygon.
        for f in self.facets:
            aux=min(set(P)-f)
            pole=min(f)
            for i,j in combinations(sorted(f),2):
                val=[self.sign((aux,i,j),k) for k in f if k not in (i,j)]
                assert all(val)
                if min(val)!=max(val):
                    continue
                self.deg[i]+=1
                self.deg[j]+=1
                if pole not in (i,j) and origin not in f:
                    self.V+=self.size((origin,pole,i,j))
        assert all(d%2==0 for d in self.deg.values())
        self.deg={k:v//2 for k,v in self.deg.items()}
        assert min(self.deg.values())>=3

    def plane(self,triangle):
        if triangle not in self.cache:
            point=self.P
            a,b,c=map(point.get,triangle)
            self.cache[triangle]={i:(n>0)-(n<0) for i,p in point.items()
                                   for n in [volume(a,b,c,p)]}
        return self.cache[triangle]

    def sign(self,triangle,i):
        return parity(triangle)*self.plane(tuple(sorted(triangle)))[i]

    def size(self,cell):
        rows=[self.P[i] for i in cell]
        return Fraction(abs(volume(*rows)),prod(row[3] for row in rows))

    def apart(self,T,U):
        # Add separating functionals, obtaining strict inequalities at
        # every unshared site. The sum vanishes on all common vertices.
        self.pairs+=1
        left,right=set(T)-set(U),set(U)-set(T)
        for tri in combinations(sorted(set(T)|set(U)),3):
            s=self.plane(tri)
            if max(s[i] for i in T)<=0<=min(s[i] for i in U) or (
                    max(s[i] for i in U)<=0<=min(s[i] for i in T)):
                left={i for i in left if s[i]==0}
                right={i for i in right if s[i]==0}
                if not left and not right:
                    return
        raise AssertionError(("no separation",T,U,left,right))

    def mesh(self,M,path=False,cycle=False):
        assert M and len(set(M))==len(M)
        assert all(tuple(sorted(set(t)))==t and len(t)==4 for t in M)
        assert set().union(*map(set,M))==set(self.P)
        table=defaultdict(list)
        total=0
        for t in M:
            V=self.size(t)
            assert V>0, ("zero volume",t)
            total+=V
            for i in t:
                face=tuple(j for j in t if j!=i)
                table[face].append(self.sign(face,i))
        assert total==self.V, ("volume mismatch",total,self.V)
        for f,signs in table.items():
            if len(signs)==1:
                assert f in self.support,(f,signs)
            else:
                assert sorted(signs)==[-1,1] and f not in self.support,(f,signs)
        for t,u in combinations(M,2):
            self.apart(t,u)
        if path or cycle:
            assert not cycle or len(M)>=3
            for t,u in zip(M,M[1:]+M[:int(cycle)]):
                assert len(set(t)&set(u))==3,("not adjacent",t,u)
        self.count["meshes"]+=1
        return {f for f,s in table.items() if len(s)==1}
