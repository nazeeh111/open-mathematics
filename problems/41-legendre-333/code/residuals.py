"""Integer affine and real spans of the residual unit-lag arrays.

A selected minor is a list of indices into the matrix of translates, with
the witness number as the slowest index and the column shift as the fastest.
"""
import json
from math import gcd
from pathlib import Path
from check_pair import check
from check_partial import check as check_axes
from lift import demand

WIDTH={1:35,73:17,10:11,121:12,211:12}


def residual(pair,h):
    report=check_axes(pair)
    complete=check(pair)
    want=sorted({1,h,h*h%333})
    demand(report['groups']==[want,want] and not report['full_solution'])
    demand(report['correlations']==complete['correlations'])
    squares={i*i%37 for i in range(1,37)}
    for t,x in enumerate(pair):
        demand([sum(x[j::37]) for j in range(37)]==
               [1]+[(-1)**t*(3 if j in squares else -3) for j in range(1,37)])
    lag=report['correlations']
    # Use the unique representative s=1 mod 3 up to negation, parametrized
    # by s=4^i mod 9 and s=2^j mod 37.
    m=[[None]*36 for _ in range(3)]
    for s in range(1,333,3):
        if s%37:
            i=(1,4,7).index(s%9)
            j=next(k for k in range(36) if pow(2,k,37)==s%37)
            demand(m[i][j] is None and (lag[s]+2)%4==0)
            m[i][j]=(lag[s]+2)//4
            demand(lag[h*s%333]==lag[s])
    demand(all(sum(t)==0 for t in m) and all(sum(t)==0 for t in zip(*m)))
    return m


def matrix(pairs,h):
    a=[]
    for pair in pairs:
        m=residual(pair,h)
        for r in range(3):
            for s in range(36):
                w=tuple(m[(r+i)%3][(s+j)%36] for i in range(2) for j in range(WIDTH[h]))
                a.append(w+(1,))
    return a


def determinant(rows):
    n=len(rows)
    a=[list(t) for t in rows]
    demand(all(len(t)==n for t in a))
    prev=1
    for i in range(n-1):
        k=next((k for k in range(i,n) if a[k][i]),None)
        if k is None:return 0
        a[i],a[k]=a[k],a[i]
        p=a[i][i]
        for k in range(i+1,n):
            v=a[k][i]
            a[k][i+1:]=[(p*x-v*y)//prev for x,y in zip(a[k][i+1:],a[i][i+1:])]
        prev=p
    return abs(a[n-1][-1])


def mod3_rank(matrix):
    # Two bit planes for entries 1 and 2. Addition by coordinate in F_3.
    pivots={}
    for row in matrix:
        a=sum(1<<i for i,t in enumerate(row) if t%3==1)
        b=sum(1<<i for i,t in enumerate(row) if t%3==2)
        while a|b:
            k=(a|b)&-(a|b)
            if b&k:a,b=b,a
            if k not in pivots:
                pivots[k]=a,b
                break
            v,u=pivots[k]
            z,t=~(a|b),~(u|v)
            a,b=(a&t)|(z&u)|(b&v),(b&t)|(z&v)|(a&u)
    return len(pivots)


def verify():
    obj=json.loads((Path(__file__).resolve().parents[1]/'evidence'/'residuals.json').read_text())
    demand(set(map(int,obj))==set(WIDTH))
    for h,w in WIDTH.items():
        pairs,minors=obj[str(h)]
        a=matrix(pairs,h)
        g=0
        for ids in minors:
            demand(len(ids)==len(set(ids))==2*w+1 and
                   all(type(i)is int and 0<=i<len(a) for i in ids))
            g=gcd(g,determinant([a[i] for i in ids]))
        ranks=(mod3_rank([r[:-1] for r in a]),mod3_rank(a))
        demand(g==(3**11 if h==1 else 1),"minor gcd")
        demand(ranks==((59,60) if h==1 else (2*w,2*w+1)),"mod 3 ranks")
        print("multiplier",h,"examples",len(pairs),"dimensions",2*w,
              "minors",len(minors),"gcd",g,"mod 3 ranks",*ranks)


if __name__=="__main__":
    verify()
