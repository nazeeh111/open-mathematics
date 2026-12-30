"""Check the norm obstructions and reconstruct all mixed column differences."""
from pathlib import Path
from itertools import product,permutations
from functools import cache
from collections import Counter
from math import gcd,prod,isqrt
import lzma,json
from periods import Z,prime_table,order,valuation,root,det,matrix
from symbols import splitting,places,roots,char19,char37
import traceforms as tr
if not __debug__:raise RuntimeError("Enable assertions.")

def data(folder,name):
    with lzma.open(folder/(name+'.txt.xz'),'rt')as f:
        for line in f:yield json.loads(line)
def primes(folder):
    q=list(data(folder,'primes'))
    assert len(q)==50242
    accept=prime_table(q)
    for v,f in data(folder,'inputs'):
        if f is not None:
            if type(f)is int:accept(f)
            else:
                for p,e in f:accept(p)
    print('Lucas proofs',len(q),flush=True)

ABC=(-3,-1,1,3)
letters=sorted({((a-c)//2,(b-c)//2)for a,b,c in product(ABC,repeat=3)})
assert len(letters)==37
SLOT={u:[(a,b,c)for a,b,c in product(ABC,repeat=3) if ((a-c)//2,(b-c)//2)==u]for u in letters}
def tiles(v):
    d,*a=v
    assert len(a)==6 and all(0<=x<37 for x in a)
    z=[letters[x] for x in a]
    assert d in (1,2) and sum(t[1]for t in z)==d
    return z+[(b-a,b)for a,b in z]+[(0,-1)]
ix={j:i%12 for i,j in enumerate(Z)}
def word(A):
    a=[SLOT[u][0]for u in A[:6]]
    a+=[(-x,-z,-y)for x,y,z in a]+[(1,-1,1)]
    return [a[ix.get(j%37,-1)][j%3]for j in range(111)]

def target(A):
    # (A+3)/2 and A/2 have the same mixed evaluation.
    w=[(x+3)//2 for x in word(A)]
    # The coefficients of the ordinary cyclic product are at most 999.
    X=sum(x<<(12*j)for j,x in enumerate(w))
    Y=sum(w[-j]<<(12*j)for j in range(111))
    t=X*Y%((1<<(12*111))-1)
    q=[167*(j==0)-((t>>(12*j))&4095)for j in range(111)]
    assert all(q[j]==q[-j]==q[(10*j)%111]for j in range(111))
    return q

def symbol_test(t,n,f):
    if f is None:
        assert n<0
        return 'negative',None
    assert n>0
    if type(f)is int:
        label,d=splitting(f)
        assert label=='even' and valuation(n,f)%(2*d)==d
        return 'valuation',None
    assert all(e>0 for p,e in f) and len(f)==len(set(p for p,e in f))
    assert prod(p**e for p,e in f)==n
    points=[]
    for p,e in sorted(f):
        kind,d=splitting(p)
        if kind=='moving':
            assert p%111 in (1,38,73)
            points.extend(places(t,p,e,d))
    if not points:return 'fixed',None
    options=[]
    for p,d,l,e in points:
        options.append([s for s in product(range(e+1),repeat=3) if min(s)==0])
    possible=[a for a in product(*options)if any(any(q)for q in a)]
    for ell,g,tag in [(37,2**31,'first'),(19,15,'second'),(19,17,'third')]:
        weights=[]
        for p,d,l,e in points:
            x=char37(p) if ell==37 else char19(p,g)
            v=[(d*x*pow(g,l+12*i,ell))%ell for i in range(3)]
            assert sum(v)%ell==0
            weights.extend(v)
        possible=[a for a in possible if not tr.inner(sum(a,()),weights)%ell]
        if not possible:return tag,None
    return 'exceptional',(points,possible)

units=[(1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1)]
def mul(a,b):
    i,j=a;k,l=b
    return i*k-j*l,i*l+j*k-j*l
def power(a,d):
    ans=(1,0)
    for _ in range(d):ans=mul(a,ans)
    return ans
def norm(a):
    i,j=a
    return i*i-i*j+j*j
def residue(a):return tuple(w%37 for w in a)
@cache
def totals(d):
    return [((a-c)//2,(b-c)//2)for a,b,c in permutations(
            (15,-13,-1) if d==1 else (-9,-1,11))]
@cache
def profiles(d,h):
    return {residue(power(s,h))for s in totals(d)}
@cache
def split(p):
    assert p%3==1
    t=(1+2*root(p,3))%p
    a,b=p,min(t,p-t)
    while b*b>p:a,b=b,a%b
    c=isqrt((p-b*b)//3)
    r=(b+c,2*c)
    assert norm(r)==p
    return r

def relative(d,n,f):
    answers={(1,0)}
    for p,e in f:
        if p==3:
            z=[power((1,-1),e)]
        elif p%3==2:
            if e%2:return []
            z=[(p**(e//2),0)]
        else:
            if p==37:h=e
            else:
                r=order(p,37)
                h=r//gcd(3,r)
                if e%h:return []
            u=split(p)
            z=[mul(power(u,j),power(tr.bar(u),e-j)) for j in range(0,e+1,h)]
        answers={mul(a,b) for a in answers for b in z}
    keep=set()
    for a in answers:
        assert norm(a)==n
        q=[mul(a,u)for u in units]
        if any(residue(w)in profiles(d,12) for w in q):keep.add(min(q))
    return sorted(keep)

def reconstruct(d,y,moving=False):
    # Noncentral coordinates give the differences from the central column.
    # For an invariant element each such coordinate occurs three times.
    width=36 if moving else 12
    assert len(y)==2*width
    diff=[(-b,a-b)for a,b in zip(y[:width],y[width:])]
    for s in (totals(d) if moving else totals(d)[:1]):
        for e in units:
            v=[mul(x,e)for x in diff]
            r=[a-(36//width)*sum(b)for a,b in zip(s,zip(*v))]
            if any(i%37 for i in r):continue
            a,b=(x//37 for x in r)
            yield tuple((a+u,b+w)for u,w in v)+((a,b),)

def verify_pair(A,B):
    # Check all cyclic products at w in the length-37 ring.
    def expanded(X):return [X[ix.get(j,-1)]for j in range(37)]
    a,b=expanded(A),expanded(B)
    for h in range(37):
        i=j=0
        for y in (a,b):
            for u,x in enumerate(y):
                k,l=mul(x,tr.bar(y[u-h]))
                i+=k;j+=l
        assert (i,j)==(167*(h==0),0)

def process(idx,v,f,cert):
    A=tiles(v)
    t=target(A)
    n=det(matrix(t))
    label,possible=symbol_test(t,n,f)
    stats=Counter({label:1})
    if label in ('negative','valuation'):
        assert cert is None
        return stats,[]
    if possible:assert idx in (5049,7358,11390)
    assert cert is not None
    assert [tuple(a)for a,U in cert]==relative(v[0],n,f)
    if not cert:return stats,[]
    T=tr.multiplication(t)
    r=tr.real_inverse(t,n)
    S=tr.multiplication(r)
    keep=set()
    for a,U in cert:
        stats['norms']+=1
        if U is None:
            assert idx in (15725,15758,16657,30129)
            stats['local']+=1
            continue
        if type(U[0])is int:
            e=tr.check_multiple(n,f,T,S,a,U)
            stats['trace '+str(e)]+=1
            sol=[U]if e==24 else []
        else:
            F=tr.dual_basis(n,f,S,a,U)
            sol,nodes=tr.enumerate_norm(U,F,n)
            stats['lattices']+=1
            stats['leaves']+=len(sol)
            stats['nodes']+=nodes
        for y in sol:keep.update(reconstruct(v[0],y))
    stats['center']+=len(keep)
    rows=[]
    for B in sorted(keep):
        if not all(g in SLOT for g in B):continue
        verify_pair(A,B)
        stats['pairs']+=1
        rows.append([idx,A,B])
    return stats,rows

def records(folder):
    c=dict(data(folder,'bases'))
    assert len(c)==10430
    rows=[[i,v,f,c.pop(i,None)]for i,(v,f)in enumerate(data(folder,'inputs'))]
    assert len(rows)==30135 and not c
    return rows
