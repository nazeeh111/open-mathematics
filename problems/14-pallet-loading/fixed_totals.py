"""Canonical prices with fixed placement totals in the seed square.

Use choose(A,B,x,y,n,style) with style "circle" or "subsets".
A verified record describes an optimal price and bounds its two ranks.
The decision about n ordinary tiles remains price_ranks.decide(*args).
All queries are in the physical coordinates of the original five inputs.
"""
from fractions import Fraction
from typing import NamedTuple

import price_ranks


def _vectors(k, n):
    """Sum the first n signed unit vectors as (real, imaginary, denominator)."""
    if n == 0 or n == (1 << k):
        return 0, 0, 1
    x, y = 1, 0
    sx, sy = 0, 0
    den = 1
    for j in range(k):
        bit = (n >> (k-j-1)) & 1
        if j == 0:
            c, s, d = 0, 1, 1
        else:
            w = 1 << (2*j)
            c, s, d = w*w-1, 2*w, w*w+1
        # Both children of earlier prefixes contribute the real factor 2c.
        sx *= 2*c
        sy *= 2*c
        if bit:
            # The negative child of the frontier now joins the sum.
            sx += c*x+s*y
            sy += c*y-s*x
        else:
            s = -s
        x, y = c*x-s*y, c*y+s*x
        den *= d
    return sx, sy, den


def _circle(k, i, j):
    x, y, p = _vectors(k,i)
    u, v, q = _vectors(k,j)
    return Fraction(i*j*p*q-x*u-y*v, (1 << k)*p*q)


def _ones(n, j):
    """Count integers in [0,n) having bit j set, least significant bit first."""
    half = 1 << j
    q, r = divmod(n, 2*half)
    return q*half+max(0,r-half)


def _both(n, i, j):
    """The two designated bits satisfy i < j."""
    half = 1 << j
    q, r = divmod(n, 2*half)
    return q*(half//2)+_ones(max(0,r-half),i)


def _squared(r, i, j):
    """Sum (1 - intersection size)^2 over a rectangle of binary strings."""
    z = i*j
    for p in range(r):
        z -= _ones(i,p)*_ones(j,p)
        for h in range(p):
            z += 2*_both(i,h,p)*_both(j,h,p)
    return z


def _subsets(k, i, j):
    r = k-1
    m, q = 1 << r, k*k
    x, y = min(i,m), min(j,m)
    z = _squared(r,x,y)+_squared(r,i-x,j-y)
    z += q*(x*(j-y)+(i-x)*y)-_squared(r,x,j-y)-_squared(r,i-x,y)
    return Fraction(z, m*q)


class Price(NamedTuple):
    board: price_ranks.Plan
    style: str

    @property
    def k(self):
        return self.board.t.bit_length()-1

    @property
    def rank(self):
        """Ordinary real matrix rank, exactly."""
        return 5 if self.style == 'circle' else 4+(self.k-1)*self.k//2

    @property
    def nonnegative(self):
        """Inclusive lower and upper integer bounds on nonnegative rank."""
        if self.style == 'circle':
            return self.k+2, 2*self.k+2
        r = self.k-1
        return 2+((3**r+(1 << r)-1) >> r), self.board.t+2

    def prefix(self,i,j):
        """Sum over the first i rows and j columns of the stochastic matrix."""
        t = self.board.t
        if type(i) is not int or type(j) is not int or not (0<=i<=t and 0<=j<=t):
            raise ValueError('invalid stochastic prefix')
        if self.style == 'circle':
            return _circle(self.k,i,j)
        return _subsets(self.k,i,j)

    def _change(self,x,y):
        p = self.board
        i = min(p.t,(p._project(x)%p.seed)//3)
        j = min(p.t,(p._project(y)%p.seed)//3)
        return Fraction(2*p.t+4,p.t*(6*p.t+8))*(p.t*self.prefix(i,j)-i*j)

    def price(self,x,y,X,Y):
        """Weight on [x,X) times [y,Y), with integer endpoints."""
        base = self.board.price(x,y,X,Y)
        return base+self._change(X,Y)-self._change(X,y)-self._change(x,Y)+self._change(x,y)


def choose(A,B,x,y,n,style):
    """Return the indicated price, or None outside the power-of-two family."""
    if type(style) is not str or style not in ('circle','subsets'):
        raise ValueError('unknown price style')
    p = price_ranks.recognize(A,B,x,y,n)
    if p is None or p.t<4 or (p.t & (p.t-1)):
        return None
    return Price(p,style)


def verify(A,B,x,y,n,certificate):
    """Verify a canonical price certificate, independently of the tile target."""
    p = certificate
    if type(p) is not Price or len(p)!=2 or type(p.style) is not str:
        return False
    if p.style not in ('circle','subsets') or not price_ranks.verify(A,B,x,y,n,p.board):
        return False
    if p != choose(A,B,x,y,n,p.style):
        return False
    t = p.board.t
    lo, hi = p.nonnegative
    return (p.prefix(t,t)==t and p.price(0,0,A,B)==p.board.optimum
            and lo<=hi and p.rank<=hi)


def encode(A,B,x,y,n,certificate):
    """One style bit followed by t and h=1 as two padded fields."""
    if not verify(A,B,x,y,n,certificate):
        raise ValueError('unverified price')
    width = max(A,B,x,y,n).bit_length()
    flag = '1' if certificate.style == 'subsets' else '0'
    return flag+''.join(format(i,f'0{width}b') for i in certificate.board[:2])


def read(A,B,x,y,n,bits):
    width = max(A,B,x,y,n).bit_length()
    if type(bits) is not str or len(bits)!=1+2*width:
        return None
    p = choose(A,B,x,y,n,'subsets' if bits[0]=='1' else 'circle')
    return p if p is not None and bits==encode(A,B,x,y,n,p) else None
