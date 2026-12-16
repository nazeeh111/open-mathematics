"""Separate checks on ordered weights, affine lines and balancing sets.

The transform uses character polynomials by convolution. The six projective
directions are distinguished when enumerating small supports.
"""
from collections import Counter
from itertools import product
from json import loads
from math import prod
from pathlib import Path


def require(flag, why):
    if not flag:
        raise ArithmeticError(why)


def character(a):
    p = [1]
    for c in [-1]*a + [4]*(18-a):
        p = [x+c*y for x,y in zip(p+[0],[0]+p)]
    return p


def choose2(k):
    return k*(k-1)//2


def compositions(m,k):
    if k == 1:
        yield (m,)
    else:
        for first in range(m+1):
            for tail in compositions(m-first,k-1):
                yield (first,)+tail


def ordered(d):
    N = 10**40
    R = range(19)
    K = list(map(character,R))
    B = K[0]
    require(sum(B) == 5**18, 'basis size')
    for i,j in product(R,R):
        require(sum(K[i][t]*K[t][j] for t in R) == (i == j)*5**18, 'transform')
    row, v, prices = loads(Path(__file__).with_name(f'pencil{d}.json').read_text())
    require(len(row) == 19 and len(v) == 171 and row[0] == 0, 'dimensions')
    require(all(type(x) is int for x in row+v), 'integer weights')
    t = iter(v)
    M = [[0]*19 for _ in R]
    for i in range(1,19):
        for j in range(i,19):
            M[i][j] = M[j][i] = (1+(i == j))*next(t)
    P = Counter()
    penalty = 0
    for g,k,r in prices:
        require(all(type(x) is int for x in (g,k,r)), 'integer prices')
        require(d <= g <= 12 and k > 0 and r >= 0, 'admissible prices')
        P[g] += k*r
        a = 1
        for m in range(16-g,g+1):
            a = a*(36+m-g)//m
        penalty += choose2(k+1)*r*a
    result = 4*sum(x*y for x,y in zip(row,B))
    for a in R:
        col = [sum(z*t for z,t in zip(K[a],h)) for h in M]
        for b in R:
            cost = 2*(sum(z*t for z,t in zip(col,K[b])) - row[a]-row[b])+P[a+b]
            dual = 2*(N*int(a+b == 5)-5**18*M[a][b])
            if a+b == 0:
                result += cost+dual
            if min(a,b) == 0:
                continue
            if d <= a+b < 36 and cost < 0:
                result += cost*min(B[a],B[b])
            if a+b >= 5 and dual < 0:
                result += dual*min(B[a],B[b])
    if d == 11:
        print('Distance at least eleven, ordered numerator',result)
        require(result > 4*210*N and not prices, 'eleven')
        return
    # Work with ordered six-tuples of weights, including all directions with
    # no zero.
    top, witness = 0, None
    for s in (13,14,15):
        for w in compositions(5*s-6*d,6):
            if max(w) > s-d:
                continue
            amount = sum(y*choose2(w.count(g-d)) for g,_,y in prices)
            if amount > top:
                top, witness = amount, (s, tuple(d+i for i in w))
    base = penalty+2*N*({9:35,10:57}[d])
    lower = 1 + (result-4*base-1)//(4*top)
    require(lower == {9:7554,10:7622}[d], 'plane bound')
    print('Ordered calculation',d,result,base,top,witness,lower)


def lines():
    vectors = [(1,x) for x in range(5)]+[(0,1)]
    def coefficient(u):
        return sum(prod((a*s+b*t)**n for (a,b),n in zip(vectors,u))
                   for s,t in product(range(5),repeat=2)) % 5
    table = {a:coefficient(a) for a in compositions(8,6) if max(a) <= 4}
    zeros = Counter(tuple(sorted(t)) for t,v in table.items() if not v)
    require(zeros == Counter({(0,0,1,2,2,3):60,(0,0,1,1,3,3):30,
                              (1,1,1,1,1,3):6,(1,1,1,1,2,2):15}), 'degree eight')
    for n in compositions(9,6):
        if max(n)>4:
            continue
        c = [table[tuple(y-(i==j) for j,y in enumerate(n))] if n[i] else 0
             for i in range(6)]
        for k in (0,1):
            require(sum(a*b*v[k] for a,b,v in zip(c,n,vectors))%5 == 0, 'translations')
        if min(n):
            require(all((b != 0) == (a == 1) for a,b in zip(n,c)), 'singletons')
    print('Line distributions',len(table),sum(zeros.values()))


def balanced(p,A,x):
    points = sorted(a*x%p for a in A)
    gaps = [b-a for a,b in zip(points,points[1:]+[p+points[0]])]
    return 2*max(gaps)<p


def grids():
    for p in (19,23,29,31):
        B = [0,1,10,12,16] if p == 19 else [0,1,2,4,8,16]
        for x in range(1,p):
            require(balanced(p,B,x), 'universal')
            require(balanced(p,[-1,0,1],x) == (p < 4*x < 3*p), 'interval')
        print('Balanced',p,B)
    for p,k,b,u in [(19,3,5,823),(23,3,6,818),(29,3,6,698),
                    (31,3,6,669),(31,4,6,845),(31,5,6,981)]:
        require(k**1000*b**u < p**u, 'outward decimal')
    for k,s in [(4,24),(5,28)]:
        A = [0]+[2**i for i in range(k-1)]
        require(sum(balanced(31,A,x) for x in range(31))==s, 'other sizes')


if __name__=='__main__':
    for distance in (9,10,11):
        ordered(distance)
    lines()
    grids()
