"""Exact bounds for the best shift-invariant column space at a fixed dimension.
The checker is self-contained, uses no eigensolver, and imports only the standard library.
"""
import argparse
from fractions import Fraction as Q
import itertools
import json
from math import gcd,comb
from pathlib import Path


def require(condition,message):
    if not condition:
        raise ValueError(message)


def fold(t,n):
    return min(t%n,(-t)%n)


def supports(m):
    n=2*m-1
    allsets=set(itertools.combinations(range(1,m),m//2))
    units=[u for u in range(1,n) if gcd(u,n)==1]
    while allsets:
        w=min(allsets)
        yield (0,)* (m%2)+w
        for u in units:
            allsets.discard(tuple(sorted(fold(u*k,n) for k in w)))


def polynomial(x,d,n):
    """d^r (1+2 sum_{k=1}^r T_k(x/d)), r=(n-1)/2."""
    prev,cur=1,x
    s=d+2*cur
    for _ in range(2,(n+1)//2):
        prev,cur=cur,2*x*cur-d*d*prev
        s=d*s+2*cur
    return s


def roots(n,d,left):
    require(type(d) is int and d>0 and type(left) is list and len(left)==(n-1)//2,
            'root data')
    previous=d
    out=[(d,d)]
    for v in left:
        require(type(v) is int and -d<v and v+1<previous,'disjoint ordered intervals')
        require(polynomial(v,d,n)*polynomial(v+1,d,n)<0,'no sign change')
        out.append((v,v+1))
        previous=v
    return out


def upper(m,record,bounds,d):
    n=2*m-1
    target=list(supports(m))
    require(type(record) is list and all(type(c['modes']) is list and
            all(type(k) is int for k in c['modes']) for c in record),'integer supports')
    require([tuple(c['modes']) for c in record]==target,'missing frequency class')
    greatest=Q(0)
    for modes,group in zip(target,record):
        total=0
        rhs=[Q(0) for k in modes]
        for alpha,entries in group['cuts']:
            require(type(alpha) is int and alpha>0 and type(entries) is list and len(entries)==n,
                    'bad multiplier or cut length')
            require(all(type(v) is int for v in entries),'integral Rayleigh witness required')
            nonzero=[(i,x) for i,x in enumerate(entries) if x]
            require(1<=len(nonzero)<=m,'cut support')
            norm=sum(x*x for i,x in nonzero)
            for l,k in enumerate(modes):
                v=sum(x*y*bounds[fold(k*(i-j),n)][int(x*y>0)] for i,x in nonzero for j,y in nonzero)
                rhs[l]+=Q(alpha*v,norm*d)
            total+=alpha
        require(total>0,'need at least one cut')
        greatest=max(greatest,max(rhs)/total)
    return greatest


def check_basis(a):
    # All pivots are tested. Stop at the first nonpositive leading minor.
    prev=1
    while a:
        p=a[0][0]
        require(p>0,'nonpositive cyclic shifted pivot')
        b=[]
        for row in a[1:]:
            bottom=[]
            for h,v in zip(a[0][1:],row[1:],strict=True):
                q,r=divmod(p*v-h*row[0],prev)
                require(r==0,'fraction-free remainder')
                bottom.append(q)
            b.append(bottom)
        prev,a=p,b


def lower(m,record,bounds,d,lo,den):
    n=2*m-1
    modes,w=tuple(record['modes']),record['weights']
    require(type(record['modes']) is list and all(type(k) is int for k in modes)
            and type(w) is list and modes in set(supports(m)) and len(w)==len(modes)
            and all(type(v) is int and v>0 for v in w),'positive mode weights')
    total=sum(w)
    col=[sum(v*bounds[fold(k*l,n)][0] for v,k in zip(w,modes)) for l in range(n)]
    # Per-entry Gram error <= 1/d, hence operator error <= m/d for each basis.
    diag=lo**2*d*total+m*total*den**2
    h=[[den**2*col[(i-j)%n]-(diag if i==j else 0) for j in range(n)] for i in range(n)]
    seen=set()
    count=0
    for tail in itertools.combinations(range(1,n),m-1):
        s=(0,)+tail
        if s in seen:
            continue
        check_basis([[h[i][j] for j in s] for i in s])
        count+=1
        for a in s:
            for sign in (1,-1):
                seen.add(tuple(sorted(sign*(j-a)%n for j in s)))
    require(len(seen)==comb(n-1,m-1),'incomplete dihedral coverage')
    return count


def verify(r):
    require(r['format']=='bw-cyclic-v1','format')
    m,lo,hi,den,d=[r[key] for key in ('m','lo','hi','den','scale')]
    require(all(type(t) is int for t in (m,lo,hi,den,d)) and m>=2 and 0<lo<hi<=den,
            'integer dimension and bracket')
    bounds=roots(2*m-1,d,r['left'])
    u=upper(m,r['dual'],bounds,d)
    require(u<=Q(hi,den)**2,'insufficient dual upper bound')
    count=lower(m,r['primal'],bounds,d,lo,den)
    return (f'm={m}: {lo}/{den} < best cyclic omega <= {hi}/{den}, '
            f'{len(r["dual"])} spectral classes, {count} basis orbits')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('files',nargs='+',type=Path)
    for path in p.parse_args().files:
        print(path,verify(json.loads(path.read_text())),flush=True)
