"""A necessary condition coupling both orientation totals to sample maxima.

The theorem uses fixed-dimensional integer programming. This implementation
first projects real linear inequalities onto the horizontal count. It checks
the remaining integer values directly if the interval is short. Returning
None means the limit was reached and never proves infeasibility.
"""
from dataclasses import dataclass

from cyclic import normalized
from period import fitting_height
from three import floor_hull


def _ceil(x,y):
    return -(-x//y)


@dataclass(frozen=True)
class _Leg:
    """At modulus m, tile width m is counted exactly on a column sample."""
    m: int
    e: int
    q: int
    r: int
    limit: int
    facets: tuple

    def restrict(self,n,lo,hi):
        """Bound X. Same-modulus items have height e, the others height m."""
        m,e,q,r = self.m,self.e,self.q,self.r
        hi = min(hi,q*self.limit)
        for u,v,L in self.facets:
            for p,t,F in self.facets:
                # v*t*e*(n-X) <= (m-r)*t*(q*L-u*X) + r*v*((q+1)*F-p*X)
                k = (m-r)*t*u+r*v*p-v*t*e
                z = (m-r)*t*q*L+r*v*(q+1)*F-v*t*e*n
                if k>0:
                    hi = min(hi,z//k)
                elif k<0:
                    lo = max(lo,_ceil(z,k))
                elif z<0:
                    return 1,0
        return lo,hi

    def capacities(self,X):
        return tuple(min((q*L-u*X)//v for u,v,L in self.facets)
                     for q in (self.q,self.q+1))

    def least(self,Y,sign,S,caps):
        """Least ordinary cap giving capacity for e*Y across all classes."""
        a,b = caps if sign>0 else caps[::-1]
        k = self.r if sign>0 else self.m-self.r
        i = self.m-k
        T = self.e*Y
        if i*a+k*b<T:
            return None
        d = sign*S
        # i*min(a,x)+k*min(b,x+d)>=T, and every used cap is nonnegative.
        z = max(0,_ceil(T-k*d,self.m))
        if k:
            z = max(z,-d,_ceil(T-i*a,k)-d)
        if i:
            z = max(z,_ceil(T-k*b,i))
        return z


def _leg(W,H,m,e):
    hull = floor_hull(-e,H,m,H//e)
    facets = [(0,1,H//m)]
    for (x,y),(z,w) in zip(hull,hull[1:]):
        u,v = y-w,z-x
        facets.append((u,v,u*x+v*y))
    return _Leg(m,e,W//m,W%m,H//e,tuple(facets))


def _joint(A,B,X,Y):
    # A,B are the two directions for a common modulus.
    caps = A.capacities(X)
    rows = B.capacities(Y)
    for sign in (1,-1):
        if sign<0 and (not A.r or not B.r):
            continue
        Q,S = A.q+(sign<0),B.q+(sign<0)
        u = A.least(Y,sign,S,caps)
        v = B.least(X,sign,Q,rows)
        if u is not None and v is not None and u+v<=Q*S:
            return True
    return False


@dataclass(frozen=True)
class Projection:
    """Orientation counts always refer to the normalized axes as supplied."""
    W: int
    H: int
    a: int
    b: int
    n: int
    lo: int
    hi: int
    legs: tuple

    def fits(self,X):
        if type(X) is not int or X<self.lo or X>self.hi:
            return False
        if not self.legs:
            return True
        x,y,v,w = self.legs
        return _joint(x,y,X,self.n-X) and _joint(v,w,self.n-X,X)

    def excluded(self,limit=256):
        """True proves impossibility. False only passes the projection."""
        if limit is not None and (type(limit) is not int or limit<0):
            raise ValueError("expected nonnegative limit or None")
        if self.lo>self.hi:
            return True
        if limit is not None and self.hi-self.lo+1>limit:
            return None
        return not any(self.fits(X) for X in range(self.lo,self.hi+1))


def projection(A,B,u,v,n):
    """Construct the test. No candidate orientation count is enumerated."""
    W,H,s,t,_ = normalized(A,B,u,v,n)
    a,b = sorted((s,t))
    W,H = fitting_height(W,a,b),fitting_height(H,a,b)
    if a==b or min(W,H)<b:
        # With equal sides the labels are interchangeable.
        lo = 0 if (W//a)*(H//b)>=n else n
        hi = n if (W//b)*(H//a)>=n else 0
        return Projection(W,H,a,b,n,lo,hi,())
    legs = (_leg(W,H,b,a),_leg(H,W,b,a),_leg(W,H,a,b),_leg(H,W,a,b))
    lo,hi = 0,n
    for leg,rev in zip(legs,(False,True,True,False)):
        if rev:
            x,y = leg.restrict(n,n-hi,n-lo)
            lo,hi = n-y,n-x
        else:
            lo,hi = leg.restrict(n,lo,hi)
    return Projection(W,H,a,b,n,lo,hi,legs)
