"""Exact amplitude recovery for a certified real frame. See README.md.

Rows are integer directions X_i. Datum b_i encodes y_i = b_i / ||X_i||.
Use verify.py for a separate check, including the premise about all row sets.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from math import lcm
from pathlib import Path
import os


def require(c,msg):
    if not c:
        raise ValueError(msg)


def parse(data):
    require(data['format']=='bw-observation-v1','input format')
    x=data['rows']
    n=len(x)
    m=(n+1)//2
    require(n==2*m-1 and m>=2,'critical dimension')
    require(all(len(row)==m and any(row) and all(type(t) is int for t in row)
                for row in x),'integer directions')
    def fraction(t):
        require(type(t) in (int,str),'use rational strings or integers')
        return Q(t)
    a=fraction(data['lower_squared'])
    require(0<a<=1,'invalid lower bound')
    b=[max(Q(0),fraction(v)) for v in data['data']]
    require(len(b)==n,'input length')
    return x,a,b


def dot(x,y):
    return sum((a*b for a,b in zip(x,y,strict=True)),Q(0))


def mv(h,x):
    return [dot(r,x) for r in h]


def inv(h):
    n=len(h)
    a=[list(row)+[Q(int(i==j)) for j in range(n)] for i,row in enumerate(h)]
    for i in range(n):
        pivot=a[i][i]
        if pivot<=0:
            raise ArithmeticError('matrix must be positive definite')
        a[i]=[v/pivot for v in a[i]]
        for j in range(n):
            if j!=i and a[j][i]:
                s=a[j][i]
                a[j]=[u-s*v for u,v in zip(a[j],a[i],strict=True)]
    return [row[n:] for row in a]


def shift(g,c):
    return [[t-(c if i==j else 0) for j,t in enumerate(row)] for i,row in enumerate(g)]


def signs(n,mask):
    return [-1 if mask>>i&1 else 1 for i in range(n)]


def energies(parts,g,constant):
    """Enumerate signed t' g t - constant as integers with a common denominator."""
    n=len(parts)
    half=n-1
    v=[mv(g,r) for r in parts]
    base=sum(dot(x,y) for x,y in zip(parts,v,strict=True))-constant
    pair=[[2*dot(x,v[j]) for j in range(i)] for i,x in enumerate(parts)]
    den=lcm(base.denominator,*(x.denominator for row in pair for x in row))
    u=[[int(x*den) for x in row] for row in pair]
    f=int(den*base)+sum(map(sum,u))
    high=[sum(u[j][i] for j in range(i+1,n)) for i in range(n)]
    low=[sum(r)-(2*r[-1] if r else 0) for r in u]
    s=[1]*n
    mask=0
    yield mask,f
    for t in range(1,1<<half):
        bit=t&-t
        k=bit.bit_length()-1
        change=-2*s[k]
        f+=change*(low[k]+high[k])
        for i in range(k):
            high[i]+=change*u[k][i]
        mask^=bit
        s[k]=-s[k]
        yield mask,f


def sub(x,y):
    return [u-v for u,v in zip(x,y,strict=True)]


def solve_pool(pool,q,centers,height):
    """Minimize a maximum of common-Hessian quadratics on a short list."""
    for k in range(1,min(len(pool),len(q)+1)+1):
        for support in combinations(pool,k):
            r=support[0]
            u=centers[r]
            z=u
            weights=[Q(1)]
            if k>1:
                diff=[sub(centers[j],u) for j in support[1:]]
                v=[mv(q,d) for d in diff]
                gram=[[dot(t,d) for d in diff] for t in v]
                rhs=[(height[j]-height[r])/2-dot(t,u)
                     for j,t in zip(support[1:],v,strict=True)]
                try:
                    coef=mv(inv(gram),rhs)
                except ArithmeticError:
                    continue
                weights=[Q(1)-sum(coef)]+coef
                if min(weights)<=0:
                    continue
                z=[x+dot(y,coef) for x,y in zip(u,zip(*diff,strict=True),strict=True)]
            qz=mv(q,z)
            vals={j:height[j]-2*dot(qz,centers[j]) for j in pool}
            if vals[r]==max(vals.values()):
                return z,dict(zip(support,weights,strict=True)),vals[r]+dot(z,qz)
    raise ArithmeticError('no support for common quadratic')


def center(q,c,h):
    pool=[next(iter(c))]
    prev=None
    while True:
        z,weights,val=solve_pool(pool,q,c,h)
        require(prev is None or val>prev,'support exchange stalled')
        qz=mv(q,z)
        vals={j:h[j]-2*dot(qz,v) for j,v in c.items()}
        j=max(vals,key=vals.get)
        if vals[j]+dot(z,qz)<=val:
            require(val<=0,'quadratic bound failed, check frame premise')
            return z,weights,val
        pool=list(weights)+[j]
        prev=val


def decode(data):
    x,a,b=parse(data)
    n=len(x); m=len(x[0])
    c2=Q(1,3) if m%2==0 else Q(2,5)
    d=[dot(row,row) for row in x]
    g=[[sum(Q(r[i]*r[j],k) for r,k in zip(x,d,strict=True)) for j in range(m)] for i in range(m)]
    parts=[[u*v/k for u in row] for row,v,k in zip(x,b,d,strict=True)]
    norm=sum(v*v/k for v,k in zip(b,d,strict=True))
    h0=inv(g)
    h1=inv(shift(g,a))
    hs=inv(shift(g,a*c2))
    def rhs(j):
        sig=signs(n,j)
        return [dot(sig,r) for r in zip(*parts,strict=True)]
    best=max(energies(parts,h0,norm),key=lambda p:p[1])[0]
    ls=mv(h0,rhs(best))
    keep=[j for j,v in energies(parts,hs,norm) if v>0]
    c={}; h={}
    for j in keep:
        if (j^keep[0]).bit_count()>=m:
            j^=(1<<n)-1
        t=rhs(j)
        c[j]=mv(h0,t)
        h[j]=dot(t,mv(h1,t))-norm
    q=[[a*a*u+(a if i==j else 0) for j,u in enumerate(r)] for i,r in enumerate(h1)]
    if c:
        z,p,value=center(q,c,h)
    else:
        z,p,value=[Q(0)]*m,{},None
    return dict(format='bw-recovery-v1',observation=data,retained=len(keep),
                anchor=keep[0] if keep else None,estimate=list(map(str,z)),
                weights=[[j,str(w)] for j,w in p.items()],
                bound=str(value) if p else None,ls_mask=best,least_squares=list(map(str,ls)))


def identical(left,right):
    return json.dumps(left,sort_keys=True,allow_nan=False)==json.dumps(right,sort_keys=True,allow_nan=False)


def store(file,rec):
    if file.exists():
        require(identical(json.loads(file.read_text()),rec),'different output already exists')
        return
    file.parent.mkdir(parents=True,exist_ok=True)
    tmp=file.with_suffix('.tmp-'+str(os.getpid()))
    tmp.write_text(json.dumps(rec,indent=2)+'\n')
    os.replace(tmp,file)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('input',type=Path)
    parser.add_argument('output',type=Path)
    args=parser.parse_args()
    data=json.loads(args.input.read_text())
    if data.get('format')=='bw-recovery-v1':
        data=data['observation']
    result=decode(data)
    from verify import verify
    print(verify(result))
    store(args.output,result)
