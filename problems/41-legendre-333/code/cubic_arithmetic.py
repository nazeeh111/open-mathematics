"""Arithmetic sieve for the four cubic subfields at conductor 333.

Fields 1 and -1 refer to the two diagonal fields. Labels 37 and 9
refer to the fields whose conductors are proper divisors. No row
symmetries are assumed when building this list.
"""
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import isqrt
from typing import NamedTuple

from quad_field import (N, add, times, star, cross, square, triples,
                        ray_possible, symbol_test, decomposition)

if not __debug__:
    raise SystemExit('Run with assertions enabled.')

I = {pow(2,i,9):i for i in range(6)}
J = {pow(2,j,37):j for j in range(36)}
U = {h:(I[h%9],J[h%37]) for h in range(333) if h%3 and h%37}
ROOTS = ((1,0),(0,1),(-1,-1))
ZERO = (0,0)
LIMIT = 167**3
PRIMES = tuple(k for k in range(2,isqrt(LIMIT)+1)
               if all(k%t for t in range(2,isqrt(k)+1)))


def scale(u,k):
    return u[0]*k,u[1]*k


LETTERS = (ZERO,)+tuple(scale(t,d) for t in ROOTS for d in (1,-1))


@cache
def factors(q):
    assert 0<q<=LIMIT
    out=[]
    for p in PRIMES:
        if p*p>q:break
        if q%p:continue
        k=0
        while q%p==0:
            k+=1
            q//=p
        out.append((p,k))
    if q>1:out.append((q,1))
    return tuple(out)


def is_norm(q):
    return all(p%3!=2 or v%2==0 for p,v in factors(q))


def jacobi(g):
    s=ZERO
    for j in range(2,37):
        s=add(s,ROOTS[g*(J[j]+J[(1-j)%37])%3])
    assert s==((-4,3) if g==1 else (-7,-3))
    return s


def trace(x):
    return 2*x[0]-x[1]


def cubic(t,x):
    # Norm of t + eta*x + conjugate(eta*x).
    u,v=x
    return t**3-3*t*N(x)-u**3-3*u*u*v+6*u*v*v-v**3


@cache
def stable(g):
    def linear(i,j):
        if g==37:return j
        if g==9:return i
        assert abs(g)==1
        return i+g*j
    return frozenset(u for u,a in U.items() if not linear(*a)%3)


@cache
def fixed(g,q):
    group=stable(g)
    for p,k in factors(q):
        D=decomposition(p,333)
        if p==3:
            if g==37 or k>=3:return frozenset()
            if g==9:continue
        elif p!=37 and 332 in D:
            if k%(2 if p%333 in stable(g) else 6):return frozenset()
            continue
        group=group&D
    return group


def rotate(u):
    return -u[1],u[0]-u[1]


def shift(x):
    return rotate(x[2]),x[0],x[1]


def flip(x):
    def inv(u):
        return times(ROOTS[2],star(u))
    return star(x[0]),inv(x[2]),inv(x[1])


def translations(x):
    for _ in range(9):
        yield x
        x=shift(x)


def dihedral(x):
    return min(*translations(x),*translations(flip(x)))


def real(x):
    return any(y==flip(y) for y in translations(x))


def mass(v):
    return sum(map(N,v))


def mod3(v):
    return sum(sum(a) for a in v)%3


@cache
def triple_table(L):
    # Choose a term of maximum norm as the first one. Among its
    # rotations by cube roots and conjugates choose a least image.
    symbols=defaultdict(list)
    k=isqrt(4*L//3)
    for a in product(range(-k,k+1),repeat=2):
        n=N(a)
        if n<=L:symbols[n].append(a)
    out=defaultdict(set)
    for r,first in list(symbols.items()):
        if r*3<L:continue
        for u in first:
            if any(times(e,v)<u for v in (u,star(u)) for e in ROOTS):continue
            for j in range(max(0,L-2*r),min(r,L-r)+1):
                z=L-r-j
                if j not in symbols or z not in symbols:continue
                for v,w in product(symbols[j],symbols[z]):
                    if (sum(u)+sum(v)+sum(w))%3!=1:continue
                    x=(u,v,w)
                    y=dihedral(x)
                    assert mass(y)==L and cross(y)==cross(x)
                    out[cross(y)].add(y)
    return {a:tuple(sorted(y)) for a,y in out.items()}


@cache
def small(g,L,B):
    if g==9:return triple_table(L).get(B,())
    assert B[1]==0 and B[0]%37==0
    return tuple(x for x in triples(L,B[0]//37)
                 if mod3(x)==1 and x==min(translations(x)))


@cache
def letters(z,e):
    return tuple(a for a in LETTERS if all((u-v)%e==0 for u,v in zip(z,a)))


class Row(NamedTuple):
    g:int
    M:int
    L:int
    h:tuple
    t:int
    W:tuple
    q:int
    G:frozenset

    def coeff(self):
        return add(scale(self.h,37),self.W if self.g==9 else ZERO)

    def periods(self):
        assert self.g==37 and (self.L-self.M)%12==0
        s=(self.L-self.M)//12
        a,b=self.W
        c=(s-a-b)//3
        assert 3*c+a+b==s
        return (self.M,c+a,c,c+b)

    def enlarge(self,u):
        h=frozenset(pow(u,i,333)*v%333 for v in self.G for i in range(36))
        assert h<=stable(self.g)
        return self._replace(G=h)

    def simple(self):
        if 112 in self.G:return False
        d=len({u%37 for u in self.G})
        e=sum(u%9==1 for u in self.G)
        if self.M%d>3 or 3<self.L<(e-1)**2:return False
        if self.coeff()!=ZERO and any(u%9 not in (1,8) for u in self.G):
            return False
        if 73 in self.G and self.q%3==2:return False
        if any(u%3==2 for u in self.G) and not square(cubic(self.L,self.coeff())):
            return False
        return True

    def possibilities(self):
        if not self.simple():return ()
        d=len({u%37 for u in self.G})
        e=sum(u%9==1 for u in self.G)
        ray=(self.g!=9 and self.h!=ZERO and symbol_test(self.q))
        test_real=260 in self.G or (self.g==9 and any(u%9==8 for u in self.G))
        out=[]
        for w in small(self.g,self.L,self.coeff()):
            if ray and not ray_possible(w):continue
            if test_real and not real(w):continue
            if e==1:
                out.append((w,()))
                continue
            options=tuple(c for c in product(*(letters(z,e) for z in w))
                          if not (self.M-mass(c))%d and mod3(c)==1)
            if options:out.append((w,options))
        return tuple(out)


@cache
def amplitudes(g):
    bound={1:83,-1:83,37:753,9:3098}[g]
    k=isqrt(4*bound//3)
    if g==9:coeff=ROOTS[1]
    elif g==37:coeff=scale(jacobi(1),37)
    else:coeff=scale(times(ROOTS[1],jacobi(g)),37)
    result=[]
    for w in product(range(-k,k+1),repeat=2):
        if not 0<N(w)<=bound or min(w,rotate(w),rotate(rotate(w)))!=w:continue
        a=N(w)*(1 if g==9 else 37)
        b=trace(times(coeff,times(w,times(w,w))))
        assert g!=9 or cubic(0,w)==b
        result.append((w,a,b))
    return result


def positive_pair(t,a,b,total=167):
    # Check the norms and second elementary symmetric functions.
    if min(t,total-t)**2<=a:return
    q=t**3-3*t*a+b
    r=(total-t)**3-3*(total-t)*a-b
    if q>0 and r>0:return q,r


@cache
def valid9(L,x):
    if min(L,167-L)**2<=N(x):return False
    q=cubic(L,x)
    r=cubic(167-L,scale(x,-1))
    return q>0 and r>0 and is_norm(q) and is_norm(r)


def fields(g):
    # Smaller primitive mean first.
    H=[(n,0) for n in (-1,0,1)] if g!=9 else [
        h for h in product(range(-3,4),repeat=2) if N(h)<=9]
    e=3 if g==37 else 1
    for M in range(56,87):
        for L in range(1,167):
            t,bad=divmod(37*M-L,36//e)
            if bad or not 1<=t<=167*e//2:continue
            if g==9:
                for w,a,b in amplitudes(g):
                    q=positive_pair(t,a,b)
                    if not q:continue
                    for h in H:
                        if valid9(L,add(w,scale(h,37))):
                            yield M,L,h,t,w,q
                continue
            for h in H:
                if not valid9(L,scale(h,37)):continue
                for w,a,b in amplitudes(g):
                    if g==37 and (sum(w)-(L-M)//12)%3:continue
                    q=positive_pair(t,a,b,167*e)
                    if not q:continue
                    assert all(n%e**3==0 for n in q)
                    yield M,L,h,t,w,tuple(n//e**3 for n in q)


@cache
def choices(g):
    counts=Counter()
    out=[]
    for M,L,h,t,w,(q,r) in fields(g):
        counts['input']+=1
        G,H=fixed(g,q),fixed(g,r)
        if not G or not H:continue
        counts['valuations']+=1
        x=Row(g,M,L,h,t,w,q,G)
        y=Row(g,167-M,167-L,scale(h,-1),(501 if g==37 else 167)-t,scale(w,-1),r,H)
        if len(G&H)>3:continue
        counts['groups']+=1
        if not x.simple() or not y.simple():continue
        counts['short']+=1
        if not x.possibilities() or not y.possibilities():continue
        counts['kept']+=1
        out.append((x,y))
    return dict(counts),tuple(out)
