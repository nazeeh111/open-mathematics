"""Separate minimum-rank price tables by individual placement queries.

Finite tests deliberately expand cell prices and aggregate exactly equal
placement sums by matching interval vectors. The lower bound on the bits
needed to encode all such tables is a counting statement, not a reader
promising a short encoding for arbitrary choices of their entries.
"""
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product

import price_ranks
from audit_price_ranks import rank

stats = Counter()


def require(ok,*why):
    if not ok:
        raise ArithmeticError(*why or ('price tables check failed',))


@lru_cache(None)
def seed(t):
    b = 3*t+2
    L = 4*b
    p = price_ranks.recognize(L,L,3,b,16*t+10)
    s = t*(6*t+8)
    P = [[int(p.price(i,j,i+1,j+1)*s) for j in range(L)] for i in range(L)]
    require(sum(map(sum,P))==s*p.optimum and rank(P)==3)
    return s,P


def windows(axis,L,n):
    """All physical intervals, grouped only when their weight vectors agree."""
    counts = Counter()
    v = Counter()
    for i in range(L):
        if i>=n and i-n in axis:
            z,d = axis[i-n]
            v[z] -= d
            if not v[z]:
                del v[z]
        if i in axis:
            z,d = axis[i]
            v[z] += d
        if i>=n-1:
            counts[tuple(sorted(v.items()))] += 1
    require(sum(counts.values())==L-n+1)
    return counts


def one(t,m,choices):
    u = 8*(t+m)
    E = 4*t+4
    a,b = 3*u+1,(3*t+2)*u+t+1
    W = 4*b
    data = W,W,a,b,16*t+10
    recognizer = price_ranks.recognize(*data)
    require(recognizer and price_ranks.verify(*data,recognizer))
    rows,cols = {},{}
    s,P = seed(t)
    unit = s*m*m
    for z in range(len(P)):
        i = z//3+1
        for j in range(m):
            d = choices[i-1][j] if i<t and z%3==2 else 0
            for offset,h in ((E+2*j,m-d),(E+2*j+1,d)):
                if h:
                    rows[u*z+offset] = (z,h)
        cols[u*z+E] = (z,1)
    M = [[P[x][y]*h for y,_ in cols.values()] for x,h in rows.values()]
    require(min(map(min,M))>=0 and rank(M)==3)
    require(sum(map(sum,M))==unit*recognizer.optimum)
    stats['price matrices'] += 1

    def price(v,w):
        return sum(h*k*P[i][j] for i,h in v for j,k in w)

    for w,h in ((a,b),(b,a)):
        for v,nv in windows(rows,W,w).items():
            for e,ne in y_windows(t,m,tuple(cols.items()),W,h):
                require(price(v,e)>=unit)
                stats['placements'] += nv*ne
                stats['distinct interval pairs'] += 1
    witnesses = []
    for i,vec in enumerate(choices,1):
        D = E
        for j,d in enumerate(vec):
            x = u*(3*i-1)+D+2*j+1
            require(0<=x<=W-a)
            total = price([v for z,v in rows.items() if x<=z<x+a],
                          [v for z,v in cols.items() if 0<=z<b])
            observed = Fraction(total,unit)
            require((observed-1)*m*m==d)
            witnesses.append(observed)
            stats['recovered entries'] += 1
    if t==2 and m==3 and choices==((1,2,0),):
        require(witnesses[1]==Fraction(11,9))
        print('Figure query',witnesses[1])
    return tuple(witnesses)


@lru_cache(None)
def y_windows(t,m,points,W,h):
    return tuple(windows(dict(points),W,h).items())


if __name__=='__main__':
    for m in (2,3):
        found = {one(2,m,(d,)) for d in product(range(m+1),repeat=m)}
        require(len(found)==(m+1)**m)
        stats['tables distinguished by exhaustive recovery'] += len(found)
    for t,m in ((3,2),(3,3),(4,3),(4,5)):
        for k in (0,1):
            one(t,m,tuple(tuple((i+j+k)%(m+1) for j in range(m)) for i in range(t-1)))
    print('All table checks passed')
    for key,n in sorted(stats.items()):
        print(key,n)
