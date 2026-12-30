"""Exact finite checks for the approximate placement-table bounds.

Run python3 -B audit_query_bounds.py beside price_ranks.py. The proof
uses order ideals and maximum-volume interpolation. These tests expand
small matrices, encode monotone paths by their subset ranks, and solve
the dimension-at-most-three reconstruction systems by integer arithmetic.
"""
from bisect import bisect_left
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb
from random import Random

import price_ranks

stats = Counter()


def require(ok, *why):
    if not ok:
        raise ArithmeticError(*why or ('query audit failed',))


@lru_cache(None)
def seed(t):
    b = 3*t+2
    L = 4*b
    unit = t*(6*t+8)
    p = price_ranks.recognize(L,L,3,b,16*t+10)
    rows = [[p.price(i,j,i+1,j+1)*unit for j in range(L)] for i in range(L)]
    require(all(x.denominator==1 for row in rows for x in row))
    return tuple(tuple(map(int,row)) for row in rows),unit


def lift(t,u,D):
    """Return one physical row coordinate, seed row and multiplicity per atom."""
    E = 4*t+4
    m = len(D[0])
    require(len(D)==t-1 and all(len(row)==m for row in D))
    require(all(all(x>=y for x,y in zip(row,row[1:])) for row in D))
    atoms = Counter()
    for j in range(m):
        prev = u
        for z in range(4*(3*t+2)):
            d = D[z//3][j] if z//3<t-1 else E
            require(E<=d<=prev and d<u)
            prev = d
            atoms[u*z+d,z] += 1
    return sorted((x,z,v) for (x,z),v in atoms.items())


def recover(t,u,D):
    """Compute query values from lifted row sums, then recover the heights."""
    E,b,a = 4*t+4,3*t+2,3*u+1
    m = len(D[0])
    P,unit = seed(t)
    vertical = [j for j in range(4*b) if u*j+E<b*u+t+1]
    weights = [(x,v*sum(P[z][j] for j in vertical)) for x,z,v in lift(t,u,D)]
    observed = []
    tails = [m]+[0]*(u-E)
    for i in reversed(range(1,t)):
        next_tails = [0]*(u-E+1)
        for r in range(E,u):
            lo = u*(3*i-1)+r
            h = sum(w for x,w in weights if lo<=x<lo+a)
            require(h%unit==0 and h>=unit*m,t,u,i,r)
            observed.append(h//unit)
            next_tails[r-E] = h//unit-m+tails[r-E+1]
        tails = next_tails
        row = tuple(E-1+sum(int(n>j) for n in tails) for j in range(m))
        require(row==tuple(D[i-1]),row,D)
    stats['literal separation queries'] += len(observed)
    return tuple(observed)


def exhaust():
    for t,u,m,expected in ((2,16,1,4),(2,16,2,10),(2,16,3,20),
                            (3,24,1,36),(3,24,2,540)):
        E = 4*t+4
        rows = combinations_with_replacement(range(u-1,E-1,-1),m)
        tables = set()
        for D in product(rows,repeat=t-1):
            if any(a<b for r,s in zip(D,D[1:]) for a,b in zip(r,s)):
                continue
            table = recover(t,u,D)
            require(table not in tables,t,u,D)
            tables.add(table)
        require(len(tables)==expected,t,u,m,len(tables))
        stats['separated placement tables'] += len(tables)


def det(A):
    if len(A)==1:
        return A[0][0]
    if len(A)==2:
        (a,b),(c,d) = A
        return a*d-b*c
    (a,b,c),(d,e,f),(g,h,i) = A
    return a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def minor(S,I,J):
    return [[S[i][j] for j in J] for i in I]


def pivot(S):
    """A rank-d product splits each order-d minor into row and column factors."""
    I,J = [],[]
    n,m = len(S),len(S[0])
    for i in range(n):
        for j in range(m):
            if det(minor(S,I+[i],J+[j])):
                I.append(i)
                J.append(j)
                break
        if len(I)==3:
            break
    d = len(I)
    require(1<=d<=3)
    def best(rows):
        value,where = max((abs(det([rows[i] for i in ix])),ix)
                          for ix in combinations(range(len(rows)),d))
        require(value)
        return where
    I = best(minor(S,range(n),J))
    J = best(list(zip(*[S[i] for i in I])))
    return I,J


def coefficients(A,rhs):
    """A vertex of |alpha|<=1, |A alpha-rhs|<=d+1 in integer price units."""
    d = len(rhs)
    constraints = [(list(row),v,d+1) for row,v in zip(A,rhs)]
    constraints += [([int(i==j) for j in range(d)],0,1) for i in range(d)]
    for selected in combinations(constraints,d):
        B = [a for a,_,_ in selected]
        q = det(B)
        if not q:
            continue
        for signs in product((-1,1),repeat=d):
            v = [h+w*s for (_,h,w),s in zip(selected,signs)]
            num = [det([row[:j]+[z]+row[j+1:] for row,z in zip(B,v)])
                   for j in range(d)]
            if all(abs(sum(x*y for x,y in zip(num,a))-h*q)<=w*abs(q)
                   for a,h,w in constraints):
                return num,q
    raise ArithmeticError('rounded system is infeasible')


def unrank_path(code,Y,Z):
    """Inverse of the subset rank sum binom(v_j+j,j+1) for nondecreasing v."""
    seq = [0]*Y
    hi = Y+Z
    for j in reversed(range(Y)):
        lo = j
        while lo+1<hi:
            mid = (lo+hi)//2
            if comb(mid,j+1)<=code:
                lo = mid
            else:
                hi = mid
        code -= comb(lo,j+1)
        seq[j] = lo-j
        hi = lo
    require(code==0)
    return seq


def ideal(H,depth,order=None):
    """Encode a nonincreasing height array and recover it after axis sorting."""
    dims = len(H),len(H[0]),depth
    if order is None:
        order = tuple(sorted(range(3),key=dims.__getitem__))
    X,Y,Z = (dims[i] for i in order)
    def count(a,b,N,occupied):
        lo,hi = 0,N
        while lo<hi:
            r = (lo+hi)//2
            if occupied(a,b,r):
                lo = r+1
            else:
                hi = r
        return lo
    def present(a,b,c):
        v = [0]*3
        for i,z in zip(order,(a,b,c)):
            v[i]=z
        return v[2]<H[v[0]][v[1]]
    restored = []
    for a in range(X):
        seq = [count(a,b,Z,present) for b in reversed(range(Y))]
        code = sum(comb(z+j,j+1) for j,z in enumerate(seq))
        require(0<=code<comb(Y+Z,Y))
        got = unrank_path(code,Y,Z)
        require(got==seq)
        restored.append(got[::-1])
        stats['monotone paths'] += 1
    def decoded(i,j,k):
        v = (i,j,k)
        a,b,c = (v[h] for h in order)
        return c<restored[a][b]
    result = [[count(i,j,depth,decoded) for j in range(dims[1])]
              for i in range(dims[0])]
    require(result==H)
    stats['order ideals'] += 1
    return result


def rounded(values,unit,M,a,subtract):
    """Encode one cumulative strip, with optional k subtraction, then recover."""
    A = []
    for i,z in enumerate(values):
        k,r = divmod(i,a)
        if not r:
            A.append([])
        h = M*z//unit-(M*k if subtract else 0)
        require(0<=h<(6 if subtract else 11)*M)
        A[-1].append(h)
    A[-1].extend([11*M]*(a-len(A[-1])))
    H = [row[::-1] for row in reversed(A)]
    H = ideal(H,11*M)
    v = [z+(k*M if subtract else 0) for k,row in enumerate(reversed(H))
         for z in reversed(row)]
    require(all(w==M*z//unit for w,z in zip(v,values)))
    return v[:len(values)]


def physical(t,u,D):
    P,unit = seed(t)
    E = 4*t+4
    rows = lift(t,u,D)
    cols = [u*z+E for z in range(len(P))]
    labels = [x for x,_,_ in rows]
    matrix = [[v*k for k in P[z]] for x,z,v in rows]
    return labels,cols,matrix,unit*len(D[0])


def check_orientation(t,u,p,xs,ys,T,unit):
    M = 32*p
    a,b = 3*u+1,(3*t+2)*u+t+1
    W = 4*b
    require(price_ranks.decide(W,W,a,b,16*t+10))
    prefix = [[0]*(len(ys)+1)]
    for row in T:
        s = 0
        v = [0]
        for j,z in enumerate(row):
            s += z
            v.append(prefix[-1][j+1]+s)
        prefix.append(v)
    require(Fraction(prefix[-1][-1],unit)==Fraction(48*t*t+96*t+42,3*t+4))
    def box(i,I,j,J):
        return prefix[I][J]-prefix[I][j]-prefix[i][J]+prefix[i][j]
    def groups(coords,length):
        pos = [bisect_left(coords,x) for x in range(W+1)]
        starts = {}
        mult = Counter()
        for x in range(W-length+1):
            cuts = pos[x],pos[x+length]
            starts.setdefault(cuts,x)
            mult[cuts] += 1
        return pos,list(starts),list(starts.values()),list(mult.values())
    xp,X,xv,nx = groups(xs,a)
    yp,Y,yv,ny = groups(ys,b)
    S = [[box(i,I,j,J) for j,J in Y] for i,I in X]
    require(min(map(min,S))>=unit)
    I,J = pivot(S)
    d = len(I)
    stats['placement matrices of rank %d'%d] += 1
    F,H = [],[]
    for j in J:
        q,Q = Y[j]
        v = rounded([box(0,i,q,Q) for i in xp],unit,M,a,True)
        F.append([v[x+a]-v[x] for x in xv])
    for i in I:
        q,Q = X[i]
        v = rounded([box(q,Q,0,j) for j in yp],unit,M,a,False)
        H.append([v[y+b]-v[y] for y in yv])
    pivot_round = [[F[l][i] for i in I] for l in range(d)]
    total = 0
    for i,rx in enumerate(nx):
        num,den = coefficients(pivot_round,[f[i] for f in F])
        for j,ry in enumerate(ny):
            got = sum(z*h[j] for z,h in zip(num,H))
            residual = abs(got*unit-den*M*S[i][j])
            require(residual<abs(den)*unit*32,t,u,p,i,j)
            require(residual<=abs(den)*unit*(2*d*(d+1)+d))
            stats['rounded values checked'] += 1
            total += rx*ry
    require(total==(W-a+1)*(W-b+1))
    stats['physical placements'] += total


def main():
    exhaust()
    H = [[6,5,0],[5,4,0],[4,4,0],[4,1,0]]
    for order in permutations(range(3)):
        ideal(H,6,order)
    rng = Random(8049)
    for t,u,p,m in ((2,16,2,1),(3,24,2,3),(3,29,9,2),(4,32,193,3)):
        E = 4*t+4
        D = []
        for _ in range(t-1):
            D.append([])
            for j in range(m):
                cap = min(D[-1][-1] if j else u-1,D[-2][j] if len(D)>1 else u-1)
                D[-1].append(rng.randint(E,cap))
        recover(t,u,D)
        xs,ys,T,unit = physical(t,u,D)
        check_orientation(t,u,p,xs,ys,T,unit)
        check_orientation(t,u,p,ys,xs,list(zip(*T)),unit)
    print('All separation, order-ideal and rounded reconstruction checks passed')
    for key,value in sorted(stats.items()):
        print(key,value)


if __name__=='__main__':
    main()
