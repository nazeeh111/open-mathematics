"""Verify a bracket for the worst square singular value using only Python integers.

Each row represents its direction divided by its own Euclidean norm. Indices start at 0.
There is no floating-point arithmetic and no reliance on Python assertions.
"""
import argparse
from fractions import Fraction
import json
import math
from pathlib import Path


def require(cond,message):
    if not cond:
        raise ValueError(message)


def dot(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))


def check_format(record):
    require(type(record) is dict and record.get('format')=='bw-direction-v1','format')
    x=record['rows']
    require(type(x) is list and len(x)>=3 and len(x)%2==1,'row count')
    m=(len(x)+1)//2
    for r in x:
        require(type(r) is list and len(r)==m and all(type(t) is int for t in r) and any(r),
                'row needs m integers, at least one nonzero')
    w=record['witness']
    require(type(w) is list and len(w)==m and all(type(t) is int and 0<=t<len(x) for t in w)
            and w==sorted(set(w)), 'expected strictly increasing witness row indices')
    a,b,d=record['lo'],record['hi'],record['den']
    require(all(type(v) is int for v in (a,b,d)) and 0<a<b and d>0,'integer bracket required')
    return x,m,w,a,b,d


def shifted(x,t,d):
    return [[dot(y,z)*(d*d-(t*t if i==j else 0)) for j,z in enumerate(x)]
            for i,y in enumerate(x)]


def check_lower(h,m):
    # Share leading principal minors among all increasing m-tuples. The active
    # matrix consists of bordered minors, with h the first such matrix.
    def visit(a,need,prev,first,prefix):
        size=len(a)
        total=0
        for i in range(size-need+1):
            v=a[i][i]
            if v<=0:
                raise ValueError(f'lower bound failed at prefix {prefix+(first+i,)}')
            if need==1:
                total+=1
                continue
            b=[]
            for j in range(i+1,size):
                row=[]
                for k in range(i+1,size):
                    q,r=divmod(v*a[j][k]-a[j][i]*a[i][k],prev)
                    require(r==0,'inexact Bareiss division')
                    row.append(q)
                b.append(row)
            total+=visit(b,need-1,v,first+i+1,prefix+(first+i,))
        return total
    count=visit(h,m,1,0,())
    require(count==math.comb(len(h),m),'incomplete enumeration')
    return count


def positive_definite(a):
    # An independent implementation of the leading-pivot test, via rational elimination.
    g=[list(map(Fraction,row)) for row in a]
    for k,row in enumerate(g):
        if row[k]<=0:
            return False
        for i in range(k+1,len(g)):
            f=g[i][k]/row[k]
            for j in range(k+1,len(g)):
                g[i][j]-=f*row[j]
    return True


def verify(record):
    x,m,w,lo,hi,d=check_format(record)
    require(not positive_definite(shifted([x[i] for i in w],hi,d)),
            'upper witness is positive definite')
    count=check_lower(shifted(x,lo,d),m)
    return f'm={m}: {lo}/{d} < omega <= {hi}/{d}, {count} bases, witness {w}'


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('certificates',type=Path,nargs='+')
    for path in p.parse_args().certificates:
        print(path,verify(json.loads(path.read_text())),flush=True)


if __name__=='__main__':
    main()
