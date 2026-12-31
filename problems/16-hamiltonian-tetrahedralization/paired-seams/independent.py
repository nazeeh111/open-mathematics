"""Independent exact replay of the two paired-seam exclusions.

Run with assertions enabled and Python >=3.10. Local fillings are enumerated
as compatible tetrahedron cliques of the required volume, without any search
for an owner of a signed face. Every point is a row (X,Y,Z,W) with W>0.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import prod
assert __debug__


def sign(t):
    return (t>0)-(t<0)


def det(a,b,c,d):
    # Expand in the first column.
    def minor(u,v,z):
        _,i,j,k=u
        _,p,q,r=v
        _,s,t,w=z
        return i*(q*w-r*t)-j*(p*w-r*s)+k*(p*t-q*s)
    return a[0]*minor(b,c,d)-b[0]*minor(a,c,d)+c[0]*minor(a,b,d)-d[0]*minor(a,b,c)


def vec(*parts):
    return tuple(sum(k*r[i]for k,r in parts)for i in range(4))


unit=((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1))
def affine(rows,weights):
    P={k:row[:3]+(sum(a*b for a,b in zip(weights,row)),)for k,row in rows.items()}
    assert weights[3] and all(t[3]>0 for t in P.values())
    return P


def nine():
    p,a,c,x=unit
    b=(-1,1,1,-1)
    q=(0,18,7,-10)
    d=(50,-20,-4,10)
    e=vec((100,p),(100,d),(-1,a),(-1,b))
    f=vec((100,q),(100,b),(-1,a),(-1,p))
    assert vec((1,p),(1,b),(1,x))==vec((1,a),(1,c))
    assert vec((1,q),(3,x))==vec((7,p),(11,a),(7,b))
    assert vec((1,q),(10,x))==vec((18,a),(7,c))
    return affine(dict(p=p,a=a,b=b,c=c,x=x,q=q,d=d,e=e,f=f),(2,2,20,15))


def fifteen():
    p,a,c,b=unit
    q=(2,3,-1,4)
    d=(4,-1,1,-1)
    s=(6,2,-1,3)
    x=vec((-1,p),(1,a),(1,c))
    r=vec((-1,p),(1,a),(1,q))
    assert vec((1,x),(1,r))==vec((5,a),(4,b))
    e=vec((20,p),(20,d),(-1,a),(-1,b))
    f=vec((20,p),(20,s),(-1,a),(-1,b))
    return affine(dict(p=p,a=a,b=b,c=c,x=x,q=q,d=d,s=s,r=r,e=e,f=f,
                       g=(8,-4,3,2000),h=(14,5,-3,2012),
                       i=(11,-7,5,10000000),j=(21,8,-5,10000020)),(1,2,6,2))


def cells(s):
    return tuple(frozenset(e)for e in s.split())


class Hull:
    def __init__(self,P):
        self.P=P
        self.V=frozenset(P)
        # A minimal dependent set of extreme points has size 4 or 5.
        # Assign an identity to each sign and side for quick conflicts.
        D=self.det
        facets=set()
        for g in combinations(P,3):
            vals={x:sign(D(*g,x))for x in P}
            assert any(vals.values()),"collinear triple"
            if not min(vals.values())<0<max(vals.values()):
                facets.add(frozenset(x for x,v in vals.items()if v==0))
        for x in P:
            assert frozenset.intersection(*(f for f in facets if x in f))=={x}
        self.facets=facets
        edges={frozenset(g)for g in combinations(P,2) if sum(set(g)<=f for f in facets)>=2}
        self.edges=edges
        root=min(P)
        vol=F(0)
        for f in facets:
            if root in f:continue
            for e in edges:
                if e<=f and min(f) not in e:
                    vol+=self.size(e|{root,min(f)})
        self.vol=vol
        self.block={}
        ct=0
        for n in (4,5):
            for v in combinations(P,n):
                z=()
                if n==4:
                    if D(*v):continue
                    z=(next(k for k in P if D(*v[:3],k)),)
                d=[(-1)**j*sign(D(*(v[:j]+v[j+1:]+z))) for j in range(n)]
                if 0 in d:continue
                A=frozenset(k for k,c in zip(v,d)if c>0)
                B=frozenset(k for k,c in zip(v,d)if c<0)
                assert len(A)>=2 and len(B)>=2
                self.block.setdefault(A,set()).add(B)
                self.block.setdefault(B,set()).add(A)
                ct+=1
        self.circuits=ct

    @lru_cache(None)
    def det(self,a,b,c,d):
        return det(self.P[a],self.P[b],self.P[c],self.P[d])

    @lru_cache(None)
    def size(self,t):
        assert len(t)==4
        return F(abs(self.det(*t)),prod(self.P[k][3]for k in t))

    @lru_cache(None)
    def bad(self,t):
        return set().union(*(self.block.get(frozenset(s),())for n in (2,3)for s in combinations(t,n)))

    def fits(self,t,u):
        # A bad pair of simplices encloses both sides of a circuit.
        return not any(g<=u for g in self.bad(t))

    def verify(self,mesh):
        assert len(mesh)==len(set(mesh)) and frozenset.union(*mesh)==self.V
        assert all(self.size(t)>0 for t in mesh)
        assert all(self.fits(t,u)for t,u in combinations(mesh,2))
        assert sum(map(self.size,mesh))==self.vol
        C=Counter(frozenset(f)for t in mesh for f in combinations(t,3))
        assert set(C.values())<={1,2}
        shell={f for f,j in C.items()if j==1}
        assert len(shell)==2*len(self.V)-4
        assert all(any(f<=g for g in self.facets)for f in shell)
        return shell

    def fill(self,local,fixed):
        S=self.verify(local+fixed)
        V=frozenset.union(*local)
        unused=self.vol-sum(map(self.size,fixed))
        badfaces={frozenset(f)for g in self.facets for f in combinations(g,3)}-S
        cand=[t for a in combinations(sorted(V),4) if self.size(t:=frozenset(a))>0
              and t not in fixed and all(self.fits(t,u)for u in fixed) and not any(f<=t for f in badfaces)]
        # Every filling is maximal: an additional compatible tetrahedron
        # would have positive volume and would overlap a chosen cell.
        adj={t:{u for u in cand if u!=t and self.fits(t,u)}for t in cand}
        def visit(chosen,todo,done,volume):
            if not todo and not done:
                if volume==unused:
                    assert self.verify(chosen+fixed)==S
                    yield chosen
                return
            pivot=max(todo|done,key=lambda u:len(adj[u]&todo))
            for t in sorted(todo-adj[pivot],key=sorted):
                if volume+self.size(t)<=unused:
                    yield from visit(chosen+(t,),todo&adj[t],done&adj[t],volume+self.size(t))
                todo.remove(t)
                done.add(t)
        yield from visit((),set(cand),set(),F(0))


def passage(M,faces):
    n=len(M)
    ends=[]
    for g in faces:
        v,=[i for i,t in enumerate(M) if g<=t]
        ends.append(v)
    a,b,c,d=ends
    if a==b or c==d:return False
    E={i:[j for j,t in enumerate(M)if len(s&t)==3]for i,s in enumerate(M)}
    @lru_cache(None)
    def reach(i,mask):
        if not(mask>>i&1):return 0
        if mask==(1<<i):return mask
        rem=mask^(1<<i)
        result=0
        for j in E[i]:
            if rem>>j&1:result|=reach(j,rem)
        return result
    allmask=(1<<n)-1
    for m in range(1,allmask):
        for x,y in ((c,d),(d,c)):
            if reach(a,m)>>x&1 and reach(b,allmask^m)>>y&1:return True
    return False


def path(M,closed=False):
    assert len(set(M))==len(M)
    assert all(len(t&u)==3 for t,u in zip(M,M[1:]+M[:int(closed)]))


X=cells("pxab pxbc pxcd pxda")
R=cells("prab prbq prqs prsa")
marks=cells("pbc pda pbq psa")
single=cells("qpb qab pbc pda")
flip0=cells("pxar pxbr pxbc pxcd pxda prbq prqs prsa")


def negative():
    H=Hull(nine())
    L=cells("pbcd pbde pade")
    R0=cells("pbqf abqf")
    G=X+cells("qpab")
    assert len(H.facets)==14 and all(len(f)==3 for f in H.facets)
    assert all(not {'p',v}<=f for v in 'xcd' for f in H.facets)
    path(R0+cells("qpab")+X+L[::-1])
    D=Hull({k:v for k,v in H.P.items()if k!='f'})
    assert set(cells("abx bcx cdx adx bcd bde ade abq"))=={f for f in D.facets if 'p' not in f}
    assert {f for f in D.facets if f not in H.facets}==set(cells("pbq abq"))
    cases=[('single',H,G,L+R0,single,{5:2,6:3,7:2})]
    K=Hull(fifteen())
    rim="aegibjhfa"
    outer={frozenset("p"+rim[k:k+2])for k in range(8)}
    base=set(cells("abrx bcx cdx adx bqr qrs ars bci cgi cdg deg ade bqj qhj qsh fsh asf"))
    assert K.facets==outer|base
    degree={v:sum(v in e for e in K.edges)for v in K.P}
    assert min(degree.values())==4 and all(degree[v]==4 for v in "xr")
    assert all(degree[v]==5 for v in "cdqs")
    L=cells("pbci pcgi pcdg pdeg pade")
    R0=cells("pbqj pqhj pqsh pfsh pasf")
    path(L+cells("pxda pxcd pxbc pxab prab prbq prqs prsa")+R0[::-1])
    cases += [('ab',K,X+R,L+R0,marks,{8:4,9:3,10:4}),
              ('xr',K,flip0,L+R0,marks,{8:1,9:4,10:6})]
    for title,H,local,fixed,ends,counts in cases:
        M=list(H.fill(local,fixed))
        assert Counter(map(len,M))==counts
        assert all(not passage(t,ends)for t in M)
        print(title,H.circuits,'circuits',len(M),'actual fillings',dict(sorted(counts.items())),'0 joins',flush=True)


if __name__=="__main__":
    negative()
