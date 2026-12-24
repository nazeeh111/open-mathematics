"""Independent proof replay of the global least-squares amplification interval.

The default upper test uses an integer C++17 program. Use --direct to test
the formula by rational inverse Gramians on every basis in small dimensions.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from math import comb,lcm
from pathlib import Path
import sys
import tempfile
from verify import ldl,dot,check

sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'design'))
from certify import positive_definite


def solver(basis):
    m=len(basis[0])
    g=[[sum(Q(x[i]*x[j],dot(x,x)) for x in basis) for i in range(m)] for j in range(m)]
    return ldl(g,Q(0))


def direct_matrix(rows,basis,inverse,z):
    m=len(basis)
    partial=solver([rows[i] for i in basis])
    h=[]
    for i in range(m):
        axis=[Q(i==j) for j in range(m)]
        a,b=inverse(axis),partial(axis)
        h.append([3*a[j]-4*b[j]+(z*z if i==j else 0) for j in range(m)])
    return h


def verify(r,exe=None):
    check(r['format']=='bw-amplification-v1','format')
    rows=r['rows']
    n=len(rows)
    m=(n+1)//2
    check(type(rows) is list and n==2*m-1 and m>=2 and all(
        type(x) is list and len(x)==m and all(type(t) is int for t in x)
        and any(x) for x in rows),'directions')
    a,b,d=[r[k] for k in ('lo','hi','den')]
    check(all(type(t) is int for t in (a,b,d)) and 0<=a<b and d>0,'endpoints')
    w=r['witness']
    check(type(w) is list and len(w)==m and all(type(i) is int and 0<=i<n for i in w)
          and w==sorted(set(w)),'witness')
    g=solver(rows)
    check(not positive_definite(direct_matrix(rows,w,g,Q(a,d))),'lower witness')
    if exe is None:
        count=0
        for basis in combinations(range(n),m):
            check(positive_definite(direct_matrix(rows,basis,g,Q(b,d))),'upper test')
            count+=1
    else:
        from accelerate import count_lower
        z=Q(b,d)**2
        mat=[]
        for i,r0 in enumerate(rows):
            y=g(r0)
            mat.append([(z-(4 if i==j else 0))*dot(r0,s)+3*dot(y,s)
                        for j,s in enumerate(rows)])
        denom=lcm(*(t.denominator for line in mat for t in line))
        scaled=[[int(t*denom) for t in line] for line in mat]
        count,_=count_lower(scaled,m,exe)
    check(count==comb(n,m),'block count')
    return f'm={m} {count} bases, {a}/{d} <= K < {b}/{d}'


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('files',nargs='+',type=Path)
    p.add_argument('--direct',action='store_true')
    p.add_argument('--sanitize',action='store_true')
    args=p.parse_args()
    with tempfile.TemporaryDirectory() as out:
        executable=None
        if not args.direct:
            from accelerate import build
            executable=build(out,sanitize=args.sanitize)
        for path in args.files:
            print(path,verify(json.loads(path.read_text()),executable),flush=True)
