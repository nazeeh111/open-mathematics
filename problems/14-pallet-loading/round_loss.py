"""Compact constructions below the timing threshold. Standard Python 3.10+.

All lengths are original lengths. A grid is [x,x+w*cols) by [y,y+h*rows).
The width is W0+d*delta+spare. Every wider pallet accepts the same witness.
Positive d is required for this construction.
"""
from math import gcd
from typing import NamedTuple


class Grid(NamedTuple):
    x: int
    y: int
    w: int
    h: int
    cols: int
    rows: int

    @property
    def count(self):
        return self.cols*self.rows


def ceil_ratio(x,y):
    return -(-x//y)


def periods(s,f):
    """Number of ordinary lanes per period and denominator for the extra lane.

    This is the simple block length. rotation_rate gives the stronger ratio.
    """
    c,e=divmod(f,s+1)
    return c+1,ceil_ratio(s,e-1) if e>1 else 0


def rotation_rate(s,f):
    """Return (c,M,n) with c*n+M complete lanes in n periods."""
    S=s+1
    c,e=divmod(f,S)
    r=e-1
    if r<=0:
        return c+1,0,1
    g=gcd(r,S)
    n=S//g if g>1 else (-pow(r,-1,S))%S
    M=ceil_ratio(n*r,S)
    return c+1,M,n


def capacity(s,f,d):
    c,M,n=rotation_rate(s,f)
    return d*c+(d*M)//n


def minimum(s,f,t):
    """Smallest d for which the guaranteed capacity is at least t."""
    c,M,n=rotation_rate(s,f)
    return ceil_ratio(t*n,c*n+M)


class Board(NamedTuple):
    a: int
    b: int
    p: int
    q: int
    f: int
    s: int
    t: int

    @property
    def delta(self):
        return self.p*self.a-self.q*self.b

    @property
    def U(self):
        return self.q*self.b

    @property
    def H(self):
        return self.a*self.f+self.b*self.s

    @property
    def N(self):
        return self.t*(self.f*self.q+self.s*self.p)

    @property
    def W0(self):
        return self.t*self.U

    @property
    def next_price(self):
        i=pow(self.q,-1,self.p)
        return (self.b+i*self.delta)//self.p

    def valid(self):
        a,b,p,q,f,s,t=self
        return (all(type(z) is int and z>0 for z in self) and s<f and a<b and
                gcd(p,q)==1 and (f-1)*(b-a)<a and self.delta>0 and
                p*(f-1)<q*f)

    def thresholds(self):
        """Return the numerical and chain lower thresholds and the rotation bound."""
        c,L=periods(self.s,self.f)
        e=self.f%(self.s+1)
        E=ceil_ratio((self.s+1)*self.t,self.s+self.f+1)
        D=ceil_ratio(self.s*self.t,c*self.s+max(0,e-1))
        return E,D,minimum(self.s,self.f,self.t)


def _lane(P,f,d,index):
    """Three or fewer grids of one folded lane. No loops over periods."""
    a,b,p,q,_,s,t=P
    U,delta=P.U,P.delta
    c,M,n=rotation_rate(s,f)
    period=((index+1)*n-1)//(c*n+M)
    z=index-c*period-(period*M)//n
    r=max(0,f%(s+1)-1)
    k=((period%n)*r)%(s+1)
    x=index*U+period*delta
    if k>0 and z==0:
        # Lane ending its wrapped vertical run at the start of this period.
        return (Grid(x,0,a,b,p,s-k),
                Grid(x,(s-k)*b,b,a,q,f),
                Grid(x-delta,(s-k)*b+f*a,a,b,p,k))
    h=(s+1)*z-k
    return tuple(g for g in (
        Grid(x+delta,0,b,a,q,h),
        Grid(x,h*a,a,b,p,s),
        Grid(x,h*a+s*b,b,a,q,f-h)) if g.count)


class Plan(NamedTuple):
    board: Board
    d: int
    loss: int
    spare: int = 0

    def valid(self):
        P,d,k,x=self
        if not (isinstance(P,Board) and P.valid() and type(d) is int and d>=1
                and type(k) is int and 0<=k<=P.q and type(x) is int and 0<=x<P.delta):
            return False
        t=P.t
        h=capacity(P.s,P.f,d)
        if k==0:
            return t<=h
        return h<t<=h+capacity(P.s,P.f-P.s-1,(k*(P.b-P.a)+x)//P.delta)

    def width(self):
        return self.board.W0+self.d*self.board.delta+self.spare

    def grids(self,index):
        """Direct access to a lane. Return at most four grids."""
        P,d,k,x=self
        if not self.valid():
            raise ValueError("outside the construction")
        if not (type(index) is int and 0<=index<P.t):
            raise IndexError("lane outside the layout")
        a,b,p,q,f,s,t=P
        U,delta=P.U,P.delta
        h=capacity(s,f,d)
        B=h*U+d*delta
        if index<h:
            if k==0:
                return _lane(P,f,d,index)
            if index==0:
                # Reflection puts the complete B^s A^f lane on the right.
                return tuple(g for g in (
                    Grid(B-U-delta,0,a,b,p,s),
                    Grid(B-U,s*b,b,a,q-k,f),
                    Grid(B-k*b,s*b,a,b,k,f-1)) if g.count)
            return tuple(g._replace(x=B-g.x-g.w*g.cols)
                         for g in _lane(P,f,d,index))
        j=index-h
        r=(k*(b-a)+x)//delta
        y=(s+1)*a
        band=(Grid(B+j*U,0,b,a,q,s+1),)
        return band+tuple(g._replace(x=B+x-r*delta+g.x,y=y+g.y)
                          for g in _lane(P,f-s-1,r,j))

    def prefix(self,n):
        if not (type(n) is int and 0<=n<=self.board.t):
            raise IndexError("invalid prefix")
        P=self.board
        return n*(P.f*P.q+P.s*P.p)-(self.loss if n else 0)

    def tile(self,index):
        P,d,k,x=self
        if not self.valid():
            raise ValueError("outside the construction")
        if not (type(index) is int and 0<=index<P.N-k):
            raise IndexError("tile outside the layout")
        lane=(index+k)//(P.f*P.q+P.s*P.p)
        index-=self.prefix(lane)
        for g in self.grids(lane):
            if index<g.count:
                i,j=divmod(index,g.cols)
                return g.x+j*g.w,g.y+i*g.h,g.w,g.h
            index-=g.count
        raise ArithmeticError("inconsistent ranking")


def build(P,d,spare=0):
    """Smallest loss in this construction. It need not be the optimum."""
    if (not isinstance(P,Board) or not P.valid() or type(d) is not int or d<1
            or type(spare) is not int or not 0<=spare<P.delta):
        raise ValueError("invalid parameters")
    left=P.t-capacity(P.s,P.f,d)
    if left<=0:
        return Plan(P,d,0,spare)
    budget=minimum(P.s,P.f-P.s-1,left)
    k=ceil_ratio(budget*P.delta-spare,P.b-P.a)
    return Plan(P,d,k,spare) if k<=P.q else None
