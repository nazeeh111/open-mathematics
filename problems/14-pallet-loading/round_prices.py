"""A two-term dual certificate for the full placement relaxation.

Use prices(A,B,a,b,n) for an upper bound on the fractional optimum or None.
The weights have a common divisor 'unit'. All box calls use original lengths
and strict upper ends. No loop runs over the board, rows, packets or tiles.
"""
from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from cyclic import normalized
from packet_rounds import _heights
from round_loss import Board, ceil_ratio
from three import floor_hull


@dataclass(frozen=True, slots=True)
class Prices:
    """A normalized description of a dual, plus the change of physical units."""

    plan: Board
    width: int
    height: int
    transpose: bool
    scale: int

    @property
    def W(self):
        return self.width//self.scale

    @property
    def d(self):
        return (self.W-self.plan.W0)//self.plan.delta

    @property
    def A(self):
        a,b,p,q,f,s,t = self.plan
        z = self.plan.delta
        x = (self.W-self.plan.W0)%z
        return q*min(p*(t-self.d)-pow(q,-1,p),ceil_ratio(b+p*x,z))

    @property
    def B(self):
        return self.A+self.plan.s

    @property
    def margin(self):
        a,b,p,q,f,s,t = self.plan
        return min(p-q, f*q-(f-1)*p)

    @property
    def unit(self):
        """Every tile has raw weight at least this much."""
        return self.plan.p*self.plan.q*self.B

    @property
    def limit(self):
        a,b,p,q,f,s,t = self.plan
        c,e = divmod(f,s+1)
        marks = (c+1)*s+max(0,e-1)
        return self.plan.N-Fraction(self.margin*(s*t-self.d*marks),self.B)

    def _columns(self, x):
        """Prefix sums of the two horizontal factors."""
        a,b,p,q,f,s,t = self.plan
        A = self.A
        points = floor_hull(-b,x,a,x//b)
        return (max(i*q+j*p for j,i in points),
                max(i*q*(A+1)+j*p*A for j,i in points))

    def _marks(self,y):
        """Number of marked rows whose one-past endpoint is at most y."""
        a,b,p,q,f,s,t = self.plan
        c,e = divmod(f,s+1)
        full,inside = divmod(y,(s+1)*a)
        base = s*min(full,c+1)
        if full<=c:
            base += min(s,inside//b)
        return base+max(0,min(s,(y-f*a)//b)-(s-max(0,e-1)))

    def _height(self,y):
        a,b,p,q,f,s,t = self.plan
        B,margin = self.B,self.margin
        m = y//a
        best = 0
        for h in range(max(0,m-2),m+1):
            j = min(h,(y-h*a)//(b-a))
            i = h-j
            cost = min(j,s) if i<=f else 0
            best = max(best,B*(q*i+p*j)-margin*cost)
        return best

    def _rows(self,y):
        """Prefix sums in effective height, with a possible unused strip."""
        y = min(y,self.plan.H)
        t = self.margin*self._marks(y)
        return self._height(y)-self.A*t,t

    def box(self,x0,y0,x1,y1):
        """Total cell price divided by unit, as an exact rational number."""
        if any(type(x) is not int for x in (x0,y0,x1,y1)):
            raise ValueError("integer coordinates required")
        if self.transpose:
            x0,y0,x1,y1 = y0,x0,y1,x1
        if not (0<=x0<=x1<=self.width and 0<=y0<=y1<=self.height):
            raise ValueError("box outside board")
        g = self.scale
        x,y,X,Y = x0//g,y0//g,x1//g,y1//g
        a,b = self._columns(x)
        c,d = self._columns(X)
        h,k = self._rows(y)
        i,j = self._rows(Y)
        return Fraction((c-a)*(i-h)+(d-b)*(j-k),self.unit)


def prices(A,B,u,v,n):
    """Return a price certificate only in the taller-wide exclusion range."""
    width,height,a,b,_ = normalized(A,B,u,v,n)
    a,b = sorted((a,b))
    if a==b:
        return None
    g = gcd(u,v)
    for W,H,flip in ((width,height,False),(height,width,True)):
        pair = _heights(H,a,b)
        if pair is None:
            continue
        f,s = pair
        # The first dearer row costs at most b extra in this interval.
        x = W//b
        y,r = divmod(n-f*x,s)
        if r or not 0<x<y or y*(f-1)>=x*f:
            continue
        t = gcd(x,y)
        board = Board(a,b,y//t,x//t,f,s,t)
        if not (board.valid() and board.delta<=board.next_price):
            continue
        c,e = divmod(f,s+1)
        marks = (c+1)*s+max(0,e-1)
        d = (W-board.W0)//board.delta
        if W-board.W0 < board.next_price and d*marks < s*t:
            return Prices(board,B if flip else A,A if flip else B,flip,g)
    return None


def verify(A,B,u,v,n,certificate):
    """Reconstruct all parameters, then check the total, without cell loops."""
    p = certificate
    if type(p) is not Prices or type(getattr(p,"plan",None)) is not Board:
        return False
    if len(p.plan)!=7 or any(not hasattr(p,k) for k in ("width","height","transpose","scale")):
        return False
    if type(p.transpose) is not bool or any(
            type(z) is not int for z in (*p.plan,p.width,p.height,p.scale)):
        return False
    return p==prices(A,B,u,v,n) and p.box(0,0,A,B)==p.limit<n
