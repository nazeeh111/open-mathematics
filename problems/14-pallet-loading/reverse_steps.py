"""A horizontal block that moves backwards in phase.

Here the pallet is (J*a+s)*b by (K*a+t)*b in the construction axes.
All returned coordinates are normalized. The residue offset in the
record is optional in the search and fully checked in the verifier.
For a given offset the canonical order is the first successful one,
trying the input wall order first. This also breaks ties on squares.
"""
from dataclasses import dataclass
from math import gcd

from cyclic import Grid, normalized


def _tile(x, y, c, d, columns, index):
    row, col = divmod(index,columns)
    return Grid(x+c*col,y+d*row,c,d,1,1)


@dataclass(frozen=True)
class Backward:
    a: int
    b: int
    s: int
    t: int
    J: int
    K: int
    offset: int
    transpose: bool

    @property
    def count(self):
        return (self.J*self.a+self.s)*(self.K*self.a+self.t)*self.b//self.a

    def parameters(self):
        """Return the minimum number of width periods and the marker data."""
        a,b,s,t = self.a,self.b,self.s,self.t
        e = s*t*b%a
        V = a-t*b%a+self.offset*a
        C = (s*V+e)//a
        w = gcd(V,C)
        return C//w,V//w,w,pow(b,-1,a)*w%a

    def tile_at(self, index):
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        g = self._read(index)
        return Grid(g.y,g.x,g.h,g.w,1,1) if self.transpose else g

    def _read(self, index):
        a,b,s = self.a,self.b,self.s
        r,l,w,q = self.parameters()
        U = (a-q)*b
        D = U+w
        p = a*b
        width = r*p+s*b
        core = l*U+p
        height = (self.K*a+self.t)*b
        hand = s*(D//a)

        def prefix(i):
            return (i*r*b//l)*(l+1)*(a-q)+i*hand

        if index < prefix(l):
            lo,hi = 0,l
            while lo+1 < hi:
                mid = (lo+hi)//2
                if prefix(mid) <= index:
                    lo = mid
                else:
                    hi = mid
            index -= prefix(lo)
            x = lo*r*b//l
            n = hi*r*b//l-x
            bottom = n*hi*(a-q)
            upper = n*(l-lo)*(a-q)
            if index < bottom:
                return _tile(x*a+s*b,0,a,b,n,index)
            if index < bottom+upper:
                return _tile(x*a,hi*U+w,a,b,n,index-bottom)
            return _tile(x*a,lo*U,b,a,s,index-bottom-upper)

        index -= prefix(l)
        if index < s*b:
            return _tile(r*p,l*U,b,a,s,index)
        index -= s*b
        cap = r*(p-D)
        if index < cap:
            return _tile(0,l*U+D,b,a,r*a,index)
        index -= cap
        extension = (height-core)//a*(width//b)
        if index < extension:
            return _tile(0,core,b,a,width//b,index)
        return _tile(width,0,a,b,(self.J-r)*b,index-extension)


def find(A, B, u, v, offset=0):
    """Return the first success at this offset. Failure leaves the case open."""
    W,H,a,b,_ = normalized(A,B,u,v,1)
    a,b = sorted((a,b))
    if type(offset) is not int or offset < 0:
        raise ValueError("expected a nonnegative integer offset")
    if a < 2 or W%b or H%b or min(W,H) < a*b:
        return None
    for X,Y,flip in ((W,H,False),(H,W,True)):
        J,s = divmod(X//b,a)
        K,t = divmod(Y//b,a)
        e = s*t*b%a
        if not e or (a-Y%a+offset*a)*(a-X%a) > e*b:
            continue
        p = Backward(a,b,s,t,J,K,offset,flip)
        r,l,_,q = p.parameters()
        if r <= J and a+l*(a-q) <= K*a+t:
            return p
    return None


def verify(A, B, u, v, n, record):
    """Validate a complete record with no search through the markers."""
    normalized(A,B,u,v,n)
    if type(record) is not Backward:
        return False
    params = vars(record)
    if params.keys() != Backward.__annotations__.keys():
        return False
    if any(type(params[k]) is not typ for k,typ in Backward.__annotations__.items()):
        return False
    j = record.offset
    if j < 0 or j > max(u,v):
        return False
    return record == find(A,B,u,v,j) and n <= record.count
