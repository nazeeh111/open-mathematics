"""Exposed splits at heights divisible by the product of the reduced sides.

Use the supplied board axes. A horizontal tile has its longer side across.
Coordinates are in units of gcd(u,v). The record gives all edges, including
a possible horizontal cap (the first coordinate in the returned profiles
is the number of horizontal intervals).
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import gcd

from cyclic import Grid, normalized, verify_grids
from three import _parts, floor_hull


@dataclass(frozen=True)
class Edge:
    """An edge (j,i) -> (j+length*q,i-length*p) of the width hull."""

    j: int
    i: int
    q: int
    p: int
    length: int

    @property
    def rhs(self):
        return self.q*self.i+self.p*self.j


def _board(A, B, u, v, n=1):
    W,H,a,b,_ = normalized(A,B,u,v,n)
    a,b = sorted((a,b))
    if min(W,H) < b or a == b or H % (a*b):
        raise ValueError("requires both orientations, distinct sides and a period height")
    return W,H,a,b,H//(a*b)


def edges(A, B, u, v):
    """All positive-price edges and a possible cap j = floor(W/b)."""
    W,_,a,b,_ = _board(A,B,u,v)
    path = floor_hull(-b,W,a,W//b)
    out = []
    for (x,y),(z,w) in zip(path,path[1:]):
        d = gcd(z-x,y-w)
        out.append(Edge(x,y,(z-x)//d,(y-w)//d,d))
    x,y = path[-1]
    if y:
        out.append(Edge(x,y,0,1,y))
    return tuple(out)


def _slack(edge, H, a, b, k, l):
    return H*edge.rhs-edge.p*a*k-edge.q*b*l


def _split(n,k):
    if type(k) is not int or not 0 <= k <= n:
        raise ValueError("expected 0 <= k <= n")


def status(A, B, u, v, n, k):
    """Decide all boundary splits and two explicit interior regions."""
    W,H,a,b,h = _board(A,B,u,v,n)
    _split(n,k)
    l = n-k
    path = edges(A,B,u,v)
    gaps = [_slack(e,H,a,b,k,l) for e in path]
    for e,d in zip(path,gaps):
        if d < max(e.p*((-a*k) % b),e.q*((-b*l) % a)):
            return "NO", ()
    for e,d in zip(path,gaps):
        if not d:
            if e.q == 0:
                # At the end cap every shorter vertical stack is possible.
                grids = [Grid(0,0,b,a,e.j,h*b)]
                full,left = divmod(l,h*a)
                if full:
                    grids.append(Grid(e.j*b,0,a,b,full,h*a))
                if left:
                    grids.append(Grid(e.j*b+full*a,0,a,b,1,left))
                return "YES", tuple(grids)
            if k%b or l%a:
                raise ArithmeticError("divisibility failed on an exposed edge")
            t,r = divmod(k//b-h*e.j,e.q)
            if r or not 0 <= t <= h*e.length:
                raise ArithmeticError("invalid integral point on a primitive edge")
            step,extra = divmod(t,h)
            grids = []
            y = 0
            for offset,layers in ((step,h-extra),(step+1,extra)):
                if not layers:
                    continue
                j,i = e.j+offset*e.q,e.i-offset*e.p
                if j:
                    grids.append(Grid(0,y,b,a,j,layers*b))
                if i:
                    grids.append(Grid(j*b,y,a,b,i,layers*a))
                y += layers*a*b
            return "YES", tuple(grids)
    # Round each count up to a full column of one period.
    J,I = -(-k//b),-(-l//a)
    if any(e.p*J+e.q*I > h*e.rhs for e in path):
        return "UNKNOWN", ()
    y = 0
    grids = []
    for j,layers in _parts(floor_hull(-b,W,a,W//b),h,J):
        i = (W-b*j)//a
        for x,width,height,cols,num in ((0,b,a,j,k),(b*j,a,b,i,l)):
            rows = layers*a*b//height
            used = min(num, cols*rows)
            full,left = divmod(used,rows)
            if full:
                grids.append(Grid(x,y,width,height,full,rows))
            if left:
                grids.append(Grid(x+full*width,y,width,height,1,left))
            if width == b:
                k -= used
            else:
                l -= used
        y += layers*a*b
    if k or l or len(grids)>8:
        raise ArithmeticError("incorrect strip decomposition")
    return "YES", tuple(grids)


def verify(A, B, u, v, n, k, grids):
    """Check an exact split using at most eight pairwise disjoint grid boxes."""
    _,_,a,b,_ = _board(A,B,u,v,n)
    _split(n,k)
    if not (type(grids) is tuple and len(grids) <= 8
            and verify_grids(A,B,u,v,n,grids)):
        return False
    return all(sum(g.columns*g.rows for g in grids if g.w == w)==target
               for w,target in ((b,k),(a,n-k)))
