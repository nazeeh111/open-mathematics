"""Rank-two prices obtained by changing both lengths.

The reader reconstructs every parameter from the five positive inputs.
All coordinates use the original physical units. A verified price proves
an upper bound. A grid certificate also attains that bound in whole tiles.
"""
from fractions import Fraction
from typing import NamedTuple

from three import floor_hull


def _support(X,a,b,q,p):
    """Largest changed length, breaking ties by the number of b-intervals."""
    return max((q*i+p*j,j,i) for j,i in floor_hull(-b,X,a,X//b))


class Price(NamedTuple):
    W: int
    H: int
    a: int
    b: int
    K: int
    p: int
    q: int
    h: int
    L: int
    transpose: bool

    @property
    def X(self):
        return self.K*self.p

    @property
    def Y(self):
        return self.q*self.h+self.p*self.L

    @property
    def value(self):
        r,s = self.X%self.q,self.Y%self.q
        loss = min(r*s,(self.q-r)*(self.q-s))
        return Fraction(self.X*self.Y-loss,self.q*self.p)

    @property
    def rows(self):
        """Numbers of rows of width-b and width-a tiles, or None."""
        if self.Y%self.q==0 and self.a*(self.Y//self.q)<=self.H:
            return self.Y//self.q,0
        if self.K%self.q==0 and self.a*(self.X//self.q)<=self.W:
            return self.h,self.L
        return None

    def tile(self,index):
        """A tile of a matching packing, only for the two grid cases."""
        if self.rows is None:
            raise ValueError("no grid asserted")
        if type(index) is not int or not 0<=index<self.value:
            raise IndexError("tile outside packing")
        r,_ = self.rows
        a,b = self.a,self.b
        if index<self.K*r:
            j,i = divmod(index,self.K)
            x,y,w,h = i*b,j*a,b,a
        else:
            j,i = divmod(index-self.K*r,self.X//self.q)
            x,y,w,h = i*a,r*a+j*b,a,b
        return (y,x,h,w) if self.transpose else (x,y,w,h)

    def _prefix(self,x,y):
        """Periodic residue price on the changed lengths."""
        q,p = self.q,self.p
        r,s = self.X%q,self.Y%q
        if not r or not s:
            return Fraction(x*y,q*p)
        # Selected residues are precisely the high counts or both low counts.
        i = (x//q)*r+min(x%q,r)
        j = (y//q)*s+min(y%q,s)
        if r+s>q:
            r,s,i,j = q-r,q-s,x-i,y-j
        # Start with the uniform product. Subtract a centered product of
        # the two selected-class indicators to set the selected square to 0.
        return Fraction(x*y,q*p)-Fraction((q*i-r*x)*(q*j-s*y),q*p*(q-r)*(q-s))

    def box(self,x,y,X,Y):
        """Sum the displayed prices on [x,X) by [y,Y)."""
        if any(type(z) is not int for z in (x,y,X,Y)):
            raise ValueError("integer coordinates required")
        if self.transpose:
            x,y,X,Y = y,x,Y,X
        if not 0<=x<=X<=self.W or not 0<=y<=Y<=self.H:
            raise ValueError("box outside board")
        u,v,U,V = (_support(j,self.a,self.b,self.q,self.p)[0] for j in (x,y,X,Y))
        return self._prefix(U,V)+self._prefix(u,v)-self._prefix(u,V)-self._prefix(U,v)


def _directed(W,H,a,b,flip):
    K,e = divmod(W,b)
    if K==0 or e>=a:
        return None
    ratio = max(Fraction(i,j+1) for j,i in floor_hull(b,b+e,a,K-1))
    if ratio<=0:
        return None
    p,q = ratio.numerator,ratio.denominator
    Y,L,h = _support(H,a,b,q,p)
    plan = Price(W,H,a,b,K,p,q,h,L,flip)
    if plan.rows is not None:
        return plan
    if L<q:
        return None
    if p*a>q*b:
        if _support(K*p,q,p,a,b)[0]>W or _support(Y,q,p,a,b)[0]>H:
            return None
    return plan


def _positive(args):
    if any(type(z) is not int or z<=0 for z in args):
        raise ValueError("five positive integers required")


def bound(A,B,x,y,n):
    """Recognize a covered orientation. Absence is inconclusive."""
    _positive((A,B,x,y,n))
    best = None
    for W,H,swap in ((A,B,False),(B,A,True)):
        for a,b in ((x,y),(y,x)):
            plan = _directed(W,H,a,b,swap)
            if plan is not None:
                if best is not None and best.value!=plan.value:
                    raise ArithmeticError("inconsistent exact prices")
                if plan.rows is not None:
                    return plan
                best = plan
    return best


def verify(A,B,x,y,n,plan):
    """Check against the original fields without expanding the board."""
    _positive((A,B,x,y,n))
    if type(plan) is not Price or len(plan)!=10 or type(plan.transpose) is not bool:
        return False
    if any(type(z) is not int for z in plan[:-1]):
        return False
    if (plan.a,plan.b) not in ((x,y),(y,x)):
        return False
    W,H = (B,A) if plan.transpose else (A,B)
    if plan!=_directed(W,H,plan.a,plan.b,plan.transpose):
        return False
    return plan.value==plan.box(0,0,A,B)


def decide(A,B,x,y,n):
    """Answer when a grid or a strict upper bound decides the target."""
    plan = bound(A,B,x,y,n)
    if plan is None:
        return None
    if not verify(A,B,x,y,n,plan):
        raise ArithmeticError("bad price certificate")
    if n>plan.value:
        return False
    return True if plan.rows is not None else None
