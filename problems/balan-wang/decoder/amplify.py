"""Compute an exact bracket for clipped amplitude least-squares amplification.

Input: bw-direction-v1. The input score is ignored. Without a proposal witness,
start with the first square block. Uses the Python standard library only.
"""
import argparse
from fractions import Fraction as F
from itertools import combinations
import json
from math import comb,isqrt,lcm
from pathlib import Path
from recover import require,dot,inv,mv,store,identical


def integers(rows):
    n=len(rows)
    m=(n+1)//2
    require(type(rows) is list and n==2*m-1 and m>=2 and all(
            type(r) is list and len(r)==m and any(r) and all(type(a) is int for a in r)
            for r in rows),'critical array of nonzero integer directions')
    return n,m


def block(h,b):
    return [[h[i][j] for j in b] for i in b]


def positive(h):
    """Exact positive definiteness by fraction-free elimination."""
    prev=1
    while h:
        pivot=h[0][0]
        if pivot<=0:
            return False
        next_rows=[]
        for r in h[1:]:
            line=[]
            for a,b in zip(r[1:],h[0][1:],strict=True):
                v,rem=divmod(pivot*a-r[0]*b,prev)
                require(rem==0,'inexact division')
                line.append(v)
            next_rows.append(line)
        prev=pivot
        h=next_rows
    return True


def first_failure(h,m,precision=88):
    """Return an exact failing m-set, or certify every m-set positive definite.

    Diagonal congruence and entrywise flooring followed by a diagonal
    subtraction give a smaller matrix. Repeat on Schur complements. If
    the rounded test fails, check every affected extension exactly.
    """
    n=len(h)
    scales=[1+isqrt(abs(h[i][i])) for i in range(n)]
    lower=[[(x<<precision)//(scales[i]*scales[j])-(n if i==j else 0)
            for j,x in enumerate(r)] for i,r in enumerate(h)]
    count=0

    def visit(mat,first,prefix):
        nonlocal count
        need=m-len(prefix)
        size=n-first
        for t in range(size-need+1):
            i=t+first
            v=mat[t][t]
            if v<=0:
                for tail in combinations(range(i+1,n),need-1):
                    b=prefix+(i,)+tail
                    if not positive(block(h,b)):
                        return b
                    count+=1
            elif need==1:
                count+=1
            else:
                order=n-i-1
                nxt=[[mat[j][k]-(mat[j][t]*mat[k][t]+v-1)//v-(order if j==k else 0)
                      for k in range(t+1,size)] for j in range(t+1,size)]
                bad=visit(nxt,i+1,prefix+(i,))
                if bad is not None:
                    return bad
        return None

    result=visit(lower,0,())
    if result is None:
        require(count==comb(n,m),'incomplete coverage')
    return result


def pencil(rows,d):
    """H(p) = X [(p/d)^2 I + 3 G^(-1)] X' - 4 diag(q), times a positive integer."""
    n,m=integers(rows)
    b=[[int(dot(x,y)) for y in rows] for x in rows]
    g=[[sum(F(r[i]*r[j],b[k][k]) for k,r in enumerate(rows))
        for j in range(m)] for i in range(m)]
    inverse=inv(g)
    y=[mv(inverse,x) for x in rows]
    c=[[3*dot(t,r)-(4*b[i][i] if i==j else 0) for j,r in enumerate(rows)]
       for i,t in enumerate(y)]
    common=lcm(*(v.denominator for r in c for v in r))
    c=[[int(v*common)*d*d for v in r] for r in c]
    b=[[z*common for z in r] for r in b]
    return b,c


def combine(base,offset,p):
    return [[x*p*p+y for x,y in zip(r,s,strict=True)] for r,s in zip(base,offset,strict=True)]


def validate(b,n,m):
    require(type(b) in (list,tuple) and len(b)==m and all(type(i) is int and 0<=i<n for i in b)
            and sorted(set(b))==list(b),'bad witness')


def estimate(data,digits=8):
    require(data.get('format')=='bw-direction-v1','input format')
    require(type(digits) is int and 0<=digits<=30,'digits must be in [0,30]')
    rows=data['rows']
    n,m=integers(rows)
    d=10**digits
    base,offset=pencil(rows,d)
    w=data.get('witness',list(range(m)))
    validate(w,n,m)
    lo=0
    count=0
    while True:
        count+=1
        require(count<=comb(n,m),'too many refinements')
        b,c=block(base,w),block(offset,w)
        require(positive(b),'singular row block')
        hi=max(d,lo+1)
        while not positive(combine(b,c,hi)):
            lo=hi
            hi*=2
        while hi-lo>1:
            mid=(hi+lo)//2
            if positive(combine(b,c,mid)):
                hi=mid
            else:
                lo=mid
        require(not positive(combine(b,c,lo)),'lower witness')
        bad=first_failure(combine(base,offset,hi),m)
        if bad is None:
            return dict(format='bw-amplification-v1',rows=rows,lo=lo,hi=hi,den=d,witness=list(w))
        w=bad
        lo=hi


def run(source,dest,digits):
    data=json.loads(source.read_text())
    result=estimate(data,digits)
    path=dest/source.name
    if path.exists():
        require(identical(json.loads(path.read_text()),result),'saved result differs')
    else:
        store(path,result)
    print(source,'  ',result['lo'],'/',result['den'],'<= K <',result['hi'],'/',result['den'],
          ' on ',result['witness'],flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('inputs',type=Path,nargs='+')
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--digits',type=int,default=8)
    args=p.parse_args()
    for src in args.inputs:
        run(src,args.output,args.digits)
