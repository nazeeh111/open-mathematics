#!/usr/bin/env python3
"""Exact local bounds for changes on eight positions, Python 3.10+.

Polynomial variables are unshifted until a comparison, when the substitution
d=(3+y)/4 and multiplication by 256 give integral coefficients. All tests
include the constant coefficient and use no floating-point arithmetic.
"""
from itertools import combinations, product
from math import comb
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Use Python without -O.")


class P(tuple):
    def __new__(cls, *a):
        assert len(a) <= 5
        return super().__new__(cls, a+(0,)*(5-len(a)))

    def __add__(self, b):
        return P(*(x+y for x,y in zip(self, poly(b))))

    __radd__ = __add__

    def __neg__(self):
        return P(*(-x for x in self))

    def __sub__(self, b):
        return self + (-b)

    def __rsub__(self, b):
        return b + (-self)

    def __mul__(self, b):
        c = [0]*9
        for i, x in enumerate(self):
            for j, y in enumerate(poly(b)):
                c[i+j] += x*y
        assert not any(c[5:])
        return P(*c[:5])

    __rmul__ = __mul__

    def __pow__(self, n):
        z = P(1)
        for _ in range(n):
            z *= self
        return z

    def shifted(self):
        return tuple(sum(self[i]*3**(i-j)*comb(i,j)*4**(4-i)
                         for i in range(j,5)) for j in range(5))


def poly(x):
    return x if isinstance(x, P) else P(x)


d = P(0,1)
q = d+d*d
rate = q*(1+8*q)
zero = (1+2*d)**4 - 8*rate


def line(n):
    return zero+n*rate


@lru_cache(None)
def T(r, k=4):
    assert k <= r <= 2*k
    return (1+d)**(2*k-r)*(1+2*d)**(r-k)


def H(a,b):
    return 8*(a+b)-a*b-48


def Q(i):
    return i*q*q


def cap(r, n):
    """Maximum raw potential for a chain vector on n total contacts."""
    return max(H(a,b) for i in range(2,5) if 2 <= r-i <= 4
               for a in range(i,7) for b in range(r-i,7) if a+b <= n)


def cap3(r, extra):
    """Only one of the two complementary coordinates can be nonempty."""
    return max([0]+[H(min(6,i+extra),r-i)
                    for i in range(2,5) if 2 <= r-i <= 4])


def vectors(mu, chain):
    """Generate a superset by allocating distinct positions to the six groups.

    The resources for the two endpoints of each edge are initially 2,2.
    If three contacts fit on just three positions, the mark supplying two
    positions is necessarily single by the three-position limit of four.
    """
    edges = list(combinations(range(4),2))
    result = set()

    def grow(j, left, v):
        if j == 6:
            result.add(tuple(v))
            return
        a,b = edges[j]
        mx = (6 if chain else 12)-mu[a]-mu[b]
        grow(j+1, left, v+[0])
        for n in range(1,mx+1):
            needed = 2 if n <= 2 else (3 if n == 3 and min(mu[a],mu[b]) == 1 else 4)
            for t in (1,2):
                u = needed-t
                if u < 1 or t > left[a] or u > left[b]:
                    continue
                if needed == 3 and ((t == mu[a] == 2) or (u == mu[b] == 2)):
                    continue
                less = list(left)
                less[a] -= t
                less[b] -= u
                grow(j+1, less, v+[n])

    grow(0, [2]*4, [])
    return sorted(result)


def interactions():
    for r in range(4,9):
        mu = [2]*(r-4)+[1]*(8-r)
        m = [i+j for i,j in combinations(mu,2)]
        vlist = vectors(mu,False)
        flist = vectors(mu,True)
        total = 0
        base = cap(r,r)
        for v in vlist:
            h = max(H(m[i]+v[i],m[5-i]+v[5-i]) for i in range(3))
            for f in flist:
                if any(a+b+c > 12-(c>0) for a,b,c in zip(m,v,f)):
                    continue
                # The mixed sum is at most d*q*cross; q >= (7/4)d.
                cross = sum(a*b for a,b in zip(v,reversed(f)))
                assert 4*cross <= 7*(h-base), (r,v,f,h,base,cross)
                assert 4*(cross-min(3*sum(f),18)) <= 7*max(0,h)
                total += 1
        print('interactions', r, len(vlist), len(flist), total)


def two():
    total = 0
    for u,v,w in product(range(2,5),repeat=3):
        # u,v are counts on old changed and untouched marks; w is the
        # number on replacements. a,b include the old support histories.
        for a in range(u,13):
            for b in range(v,13):
                for c in range(w,13-a):
                    h = H(a+c,b)
                    assert h >= cap(w+v,w+v) or h >= 0
                    assert h-H(a,b) == c*(8-b)
                    if h < 0:
                        assert b <= 3
                    total += 1
    print("two units",total)


def width(n):
    u = n*n//3
    v = (n//3)*((n+1)//3)*((n+2)//3)
    if n >= 16:
        u = min(u,10*n-72)
        v = min(v,(19*u+54*(n-12))//15)
    return 1+n*d+u*d*d+v*d**3


def width_checks():
    total = 0
    for n in range(16,57):
        # If all chains have at least two elements, bound the sums of
        # consecutive link sizes separately on each chain.
        for k in range(1,n+1):
            assert min(4,k)*(n-k)+12*max(0,k-4) <= 4*(n-k)+12*(k-4)
            if k >= 2:
                assert min(2,k-2)*(n-k)+12*max(0,k-4) <= 2*(n-k)+12*(k-4)
            total += 1
        u = min(n*n//3,10*n-72)
        need = 19*u+54*(n-12)
        small = min(u,3*(n-3)+(n-3)**2//4)
        assert 10*small + 9*(16*n-144) <= need
        assert 15*((n-1)**2//4) <= need
    print("width tests",total)

reports = {}


def test(name, p, *, zero_ok=False):
    a = p.shifted()
    assert min(a) >= 0 and (a[0] or zero_ok), (name,p,a)
    count, lo, eq = reports.get(name,(0,a,0))
    reports[name] = count+1, tuple(min(x,y) for x,y in zip(lo,a)), eq+(a[0]==0)


def link(n,r,a):
    p = n-r
    h = min(6 if r==8 else 8,(p+min(8,p))//4)
    l = min(h,4 if r==8 else 6)
    return a*d*(T(r-a,3)+h*d+(h*h//4+2*l)*d*d)


def outer_and_four():
    for n in range(57):
        test('no cut',line(56)-width(n))
        if n < 16:
            v = P(1)
            for i in range(4):
                v *= 1+((n+i)//4)*d
            test('small',line(56)-v)
        for r in range(4,min(8,n)+1):
            for a in (1,2):
                if not 3 <= r-a <= 6:
                    continue
                w = width(n-a)+link(n,r,a)
                test('start',line(n)-w-Q(cap(r,n)),zero_ok=n==r==8)
                test('early',line(n)+Q(5*max(8-n,0))-w,zero_ok=n==r==8)
                test('end',T(r)+(n-r)*rate-w-min(3*(n-r),18)*q*d,
                     zero_ok=n==r)
                for t in range(4,9):
                    if n <= r+t:
                        continue
                    for b in (1,2):
                        if not 3 <= t-b <= 6:
                            continue
                        u = width(n-a-b)+link(n,r,a)+link(n,t,b)+Q(max(0,cap(t,n)))
                        test('four',T(r)+Q(cap(r,r))+(n-r)*rate-u)


def direct_four():
    # Alternating initial and terminal marks around a cycle.
    for marks in product((1,2),repeat=8):
        r = sum(marks[::2])
        t = sum(marks[1::2])
        coeff = [0]*5
        for mask in range(256):
            if mask & ((mask<<1) | (mask>>7)):
                continue
            v = 1
            for i in range(8):
                if mask>>i & 1:
                    v *= marks[i]
            coeff[mask.bit_count()] += v
        test('cycle',T(r)+Q(cap(r,r))+t*rate-P(*coeff)-Q(max(0,cap(t,r+t))))


def three():
    for s,i,j in product((1,2),range(3,7),range(3,7)):
        for m in range(31-i-j):
            u = min(m*m//4,3*m-8 if m>=4 else 9)
            between = 3+(i-3)+(j-3)+min(i-3,j-3)
            b = between+m*((1 if i==3 else 2)+(1 if j==3 else 2))
            z = (1+s*d)*(T(j,3)-1+m*d+(u+b)*d*d)
            ex = (1 if i==3 else 2) if not m else i+m
            test('three',Q(cap(i+s,i+s))+(m+j)*rate-z-Q(cap3(j+s,ex)))


if __name__ == '__main__':
    two()
    width_checks()
    outer_and_four()
    direct_four()
    three()
    for label,(num,low,eq) in reports.items():
        print(label,num,*low,'ties',eq)
    interactions()
    assert line(56) == P(1,56,456,800,400)
    print('extremal',*line(56),'scaled shift',*line(56).shifted())
