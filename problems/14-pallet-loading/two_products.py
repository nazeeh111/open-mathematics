"""Exact minimum costs among rank-at-most-two prices on a wall family.

bound returns a certificate or None. decide rejects targets exceeding the
cost and otherwise gives a decision only for an exact grid. A certificate
of a fractional upper bound need not settle the ordinary packing problem.
All coordinates are in the original physical units.
"""

from fractions import Fraction
from math import gcd
from typing import NamedTuple


class Price(NamedTuple):
    X: int
    Y: int
    a: int
    b: int

    @property
    def grid(self):
        return self.X%self.a == 0 or self.Y%self.a == 0

    @property
    def area(self):
        return Fraction(self.X*self.Y,self.a*self.b)

    @property
    def value(self):
        a = self.a
        w,z = self.X%a,self.Y%a
        return Fraction(self.X*self.Y-min(w*z,(a-w)*(a-z)),a*self.b)

    def box(self,x,y,X,Y):
        """Sum the optimal two-product price in a box with upper ends excluded."""
        if any(type(t) is not int for t in (x,y,X,Y)):
            raise ValueError('integer coordinates required')
        if not 0 <= x <= X <= self.X or not 0 <= y <= Y <= self.Y:
            raise ValueError('box outside board')
        a,b = self.a,self.b
        if self.grid:
            return Fraction((X-x)*(Y-y),a*b)
        w,z = self.X%a,self.Y%a
        high = w+z <= a

        def other(s,r):
            u,v = divmod(s,a)
            return u*(a-r)+max(0,v-r) if high else u*r+min(v,r)

        i = other(X,w)-other(x,w)
        j = other(Y,z)-other(y,z)
        c,d = (w,z) if high else (a-w,a-z)
        num = ((X-x-i)*j*(a-c) + i*(Y-y-j)*(a-d) + (a-c-d)*i*j)
        return Fraction(num,b*(a-c)*(a-d))


def bound(A,B,x,y,n):
    """Check the two congruences and guards. No residue enumeration."""
    if any(type(z) is not int or z<=0 for z in (A,B,x,y,n)):
        raise ValueError('five positive integers required')
    for a,b in (tuple(sorted((x,y))), tuple(sorted((x,y),reverse=True))):
        if A%b or B%b:
            continue
        plan = Price(A,B,a,b)
        if plan.grid or min(A,B)//b >= a//gcd(a,b):
            return plan
    return None


def verify(A,B,x,y,n,price):
    """Check the price family, cost and original input, independent of n."""
    if type(price) is not Price or len(price)!=4 or any(type(z) is not int for z in price):
        return False
    return (price == bound(A,B,x,y,n)
            and price.box(0,0,A,B) == price.value <= price.area)


def decide(A,B,x,y,n):
    p = bound(A,B,x,y,n)
    if p is None:
        return None
    if not verify(A,B,x,y,n,p):
        raise ArithmeticError('rank-two cost identity failed')
    if n>p.value:
        return False
    return True if p.grid else None
