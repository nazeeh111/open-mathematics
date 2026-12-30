"""Two-factor upper certificates for fractional pallet loading.

A,B,u,v,n are the original five integers of TOPP 55. A successful find()
excludes n even for the placement relaxation. Failure means only that
this price family is inconclusive. No search below visits individual
tiles, rows, columns, marks or placements.
"""
from bisect import bisect_right
from fractions import Fraction as Q
from math import gcd
from typing import NamedTuple

from cyclic import normalized
from three import floor_hull


class Price(NamedTuple):
    flip: bool
    z_num: int
    z_den: int
    v_num: int
    v_den: int

    @property
    def z(self):
        return Q(self.z_num,self.z_den)

    @property
    def v(self):
        return Q(self.v_num,self.v_den)


class Axis(NamedTuple):
    W: int
    H: int
    a: int
    b: int
    f: int
    s: int

    @property
    def m(self):
        return self.f+self.s

    @property
    def K(self):
        c,e = divmod(self.f,self.s+1)
        return (c+1)*self.s+max(e-1,0)

    @property
    def Z(self):
        if self.f>1:
            return Q(self.f,self.f-1)
        return Q(1+self.m*(self.W//self.a))

    @property
    def rho(self):
        return Q(self.s-1,self.s)

    def permitted(self,z,v):
        return (type(z) is Q and type(v) is Q and 1<=z<=self.Z
                and self.rho*z<=v<=z)


def _axis(W,H,a,b):
    if a>=b:
        return None
    m,d = divmod(H,a)
    s = d//(b-a)
    if 0<s<m:
        return Axis(W,H,a,b,m-s,s)
    return None


def _directions(A,B,u,v,n):
    W,H,a,b,_ = normalized(A,B,u,v,n)
    a,b = sorted((a,b))
    return _axis(W,H,a,b),_axis(H,W,a,b)


class _Envelope:
    """The affine pieces of X(t) = max(i+j*t : a*i+b*j <= W)."""

    def __init__(self,W,a,b):
        lines = floor_hull(-b,W,a,W//b)
        self.lines = lines
        self.steps = tuple(Q(c-d,k-j) for (j,c),(k,d) in zip(lines,lines[1:]))
        self.slopes = tuple(j for j,_ in lines)

    def line(self,t):
        """Return slope first, then intercept."""
        return self.lines[bisect_right(self.steps,t)]

    def __call__(self,t):
        j,i = self.line(t)
        return i+j*t


def _total(p,z,v,X,Y):
    """X and Y are X(z) and X(v) in the article."""
    P = X/z
    return p.m*P+(1-1/z)*(p.K*Y-(p.K-p.s)*v*P)


def _bound(p,z,v):
    X = _Envelope(p.W,p.a,p.b)
    return _total(p,z,v,X(z),X(v))


def _validate(A,B,u,v,n,proof):
    axes = _directions(A,B,u,v,n)
    if type(proof) is not Price or len(proof)!=5 or type(proof.flip) is not bool:
        return None
    if any(type(x) is not int for x in proof[1:]) or min(proof.z_den,proof.v_den)<=0:
        return None
    p = axes[int(proof.flip)]
    if p is not None and p.permitted(proof.z,proof.v):
        return p
    return None


def limit(A,B,u,v,proof):
    """Check the shape and parameters and return the exact dual value."""
    p = _validate(A,B,u,v,1,proof)
    if p is None:
        raise ValueError("invalid price record or inapplicable height")
    return _bound(p,proof.z,proof.v)


def verify(A,B,u,v,n,proof):
    """Read a supplied record independently of how it was chosen."""
    p = _validate(A,B,u,v,n,proof)
    return p is not None and _bound(p,proof.z,proof.v)<n


def _marks(p,y):
    """Count endpoints at most y on the changed height axis."""
    s,f,m = p.s,p.f,p.m
    c,e = divmod(f,s+1)
    # Omit the final full group if its first coordinate f is shifted.
    groups = c+int(e>0)
    period = (s+1)*m
    k,r = divmod(y,period)
    n = min(k,groups)*s
    if k<groups:
        n += min(s,r//(m+1))
    tail = s if e==0 else e-1
    j = min(s,(y-(f-1)*m)//(m+1))
    return n+max(0,j-(s-tail))


def _potential(p,y,z,lam):
    """At most four pairs can give the penalized maximum."""
    g = y//p.m
    value = Q(0)
    for length in (g,g-1):
        if length<0:
            continue
        top = min(length,y-length*p.m)
        for j in (top,min(top,length-p.f-1)):
            if j>=0:
                penalty = min(j,p.s) if length-j<=p.f else 0
                value = max(value,length+j*(z-1)-lam*penalty)
    return value


def _vertical(p,y,z,v):
    h = max((i+j)*p.m+j for j,i in floor_hull(-p.b,y,p.a,y//p.b))
    # On the clipped interval the mark weight is beta = z - 1.
    charge = (z-1)*_marks(p,h)
    lam = (z-1)*(1-v/z)
    return _potential(p,h,z,lam)-v/z*charge,charge


def _horizontal(p,x,z,v):
    X = _Envelope(x,p.a,p.b)
    return X(z),X(v)


def box(A,B,u,v,proof,x0,y0,x1,y1):
    """Price of any rectangle of integer cells in original coordinates."""
    if (any(type(x) is not int for x in (x0,y0,x1,y1))
            or not (0<=x0<=x1<=A and 0<=y0<=y1<=B)):
        raise ValueError("invalid query rectangle")
    p = _validate(A,B,u,v,1,proof)
    if p is None:
        raise ValueError("invalid price record or inapplicable height")
    flip,z,c = proof.flip,proof.z,proof.v
    if flip:
        x0,y0,x1,y1 = y0,x0,y1,x1
    g = gcd(u,v)
    l0,l1 = _horizontal(p,x0//g,z,c)
    r0,r1 = _horizontal(p,x1//g,z,c)
    d0,d1 = _vertical(p,y0//g,z,c)
    t0,t1 = _vertical(p,y1//g,z,c)
    return ((r0-l0)*(t0-d0)+(r1-l1)*(t1-d1))/z


def _cuts(p,X):
    """Intervals on which an optimizing v is constant, z or rho*z."""
    rho,end = p.rho,p.Z
    cuts = {Q(1),end}
    for t in X.steps:
        if 1<t<end:
            cuts.add(t)
        if rho and rho<t<rho*end:
            cuts.add(t/rho)
    # Crossings of the decreasing threshold tau(z) with the hull slopes.
    k = p.K-p.s
    if k:
        ends = sorted(cuts)
        for lo,hi in zip(ends,ends[1:]):
            j,i = X.line((lo+hi)/2)
            if not i:
                continue
            first = bisect_right(X.slopes,k*(j+i/hi)/p.K)
            stop = bisect_right(X.slopes,k*(j+i/lo)/p.K)
            for slope in X.slopes[first:stop]:
                cuts.add(Q(k*i,p.K*slope-k*j))
    return sorted(cuts)


def _argmin(p,X,z):
    """Either (ratio,None) meaning v=ratio*z or (None,fixed v)."""
    tau = (p.K-p.s)*X(z)/(p.K*z)
    j = bisect_right(X.slopes,tau)
    if j==len(X.slopes) or X.steps[j-1]>=z:
        return Q(1),None
    v = X.steps[j-1]
    if v<=p.rho*z:
        return p.rho,None
    return None,v


def _pieces(p,X):
    """Yield triples of an inclusive z interval and its choice of v."""
    cuts = _cuts(p,X)
    if len(cuts)==1:
        yield cuts[0],cuts[0],(Q(1),None)
    for lo,hi in zip(cuts,cuts[1:]):
        yield lo,hi,_argmin(p,X,(lo+hi)/2)


def _trials(p,n):
    X = _Envelope(p.W,p.a,p.b)
    for low,high,(ratio,fixed) in _pieces(p,X):
        def test(t):
            z = 1/t
            v = fixed if ratio is None else ratio*z
            gap = _total(p,z,v,X(z),X(v))-n
            return (gap if ratio is None else t*gap),z,v

        # In t=1/z the first return value is quadratic or simpler.
        left,right = 1/high,1/low
        y0,z,v = test(left)
        yield y0,z,v
        if left==right:
            continue
        y1,z,v = test(right)
        yield y1,z,v
        middle = (left+right)/2
        ym = test(middle)[0]
        curvature = y0+y1-2*ym
        if curvature>0:
            t = middle+(right-left)*(y0-y1)/(4*curvature)
            if left<t<right:
                yield test(t)


def find(A,B,u,v,n):
    """Return a strict exclusion from this family, or None if none exists."""
    for k,p in enumerate(_directions(A,B,u,v,n)):
        if p is not None:
            for gap,z,c in _trials(p,n):
                if gap<0:
                    proof = Price(bool(k),z.numerator,z.denominator,c.numerator,c.denominator)
                    if not verify(A,B,u,v,n,proof):
                        raise ArithmeticError("invalid exclusion")
                    return proof
    return None
