"""Shortest lists preserving the integer splits of the modular inequalities.

The rows may cut off fractional points. At a period height minimum_scales
also realizes them as actual scales. Passing splits need not pack.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import gcd

from integer_strip import _locate
from scale_bounds import Scale, _board, inequality
from scale_facets import polygon
from three import floor_hull


@dataclass(frozen=True)
class Minimum:
    """Each (a,b,c) means a*k+b*l <= c. Each pair is an excluded split."""

    rows: tuple[tuple[int, int, int], ...]
    excluded: tuple[tuple[int, int], ...]


def _vertices(K, rows):
    """Include every upper vertex of the integer hull in the capped box."""
    lines = [(a,b,c) for a,b,c in rows if b]
    points = set()
    for a,b,c in lines:
        # Integers x at which (c-a*x)/b is a least upper bound.
        lo, hi = 0, K
        for i,j,r in lines:
            m = b*i-a*j
            t = b*r-c*j
            if m > 0:
                hi = min(hi, t//m)
            elif m < 0:
                lo = max(lo, -(t//-m))
            elif t < 0:
                hi = -1
        if lo <= hi:
            points.update((lo+x,y) for x,y in floor_hull(-a,c-a*lo,b,hi-lo))
    return tuple(sorted(points))


def _task(A, B, u, v, free_caps):
    if type(free_caps) is not bool:
        raise ValueError("free_caps must be Boolean")
    poly = polygon(A,B,u,v)
    K,L = poly.caps
    rows = [(1,0,K), (0,1,L)] + [(r.h,r.v,r.bound) for r in poly.rows]
    # The pure grids attain both axis intercepts.
    vertices = _vertices(K,rows)
    if free_caps:
        return K,L,rows[2:],vertices
    return K+1,L+1,rows,vertices


def _feasible(K, L, rows):
    """Find an integer pair in [0,K] x [0,L] satisfying the given rows."""
    sides = [[(0,L,1,0)],[(0,0,1,0)]]
    flat = []
    for a,b,c in rows:
        if b == 0:
            flat.append((-a,c,0))
        else:
            sides[b < 0].append((-a,c,abs(b),0))
    for side in sides:
        side.sort(key=lambda r: Q(r[0],r[2]), reverse=True)
    return _locate(0,0,K,flat,sides)


def _outside(K, L, rows, chosen):
    for a,b,c in rows:
        hit = _feasible(K,L,[*chosen,(-a,-b,-1-c)])
        if hit is not None:
            return hit
    return None


def minimum(A, B, u, v, *, free_caps=False):
    """A shortest list for nonnegative integer pairs with optional free caps.

    The first coordinate counts tiles with the longer side across the board.
    """
    K,L,rows,V = _task(A,B,u,v,free_caps)
    chosen,excluded = [], []
    N = (K+L+2)**2+1
    while (witness:=_outside(K,L,rows,chosen)) is not None:
        low,high=0,N
        while high-low>1:
            j=(low+high)//2
            c,p,q=max((j*p+(N-j)*q,p,q) for p,q in V)
            hit=_outside(K,L,rows,chosen+[(1,-1,p-q-1),(j,N-j,c)])
            if hit is None:
                low=j
            else:
                high=j
                witness=hit
        if not 0<low<N:
            raise ArithmeticError('endpoint spacing failed')
        a,b=low,N-low
        g=gcd(a,b)
        a,b=a//g,b//g
        c=max(a*p+b*q for p,q in V)
        if a*witness[0]+b*witness[1]<=c:
            raise ArithmeticError('missing exclusion')
        chosen.append((a,b,c))
        excluded.append(witness)
        if len(chosen)>len(rows):
            raise ArithmeticError("inconsistent greedy step")
    return Minimum(tuple(chosen),tuple(excluded))


def _interval(V, k, l):
    """Open interval of normalized positive prices excluding (k,l)."""
    left,right = Q(0),Q(1)
    for p,q in V:
        m = k-l-p+q
        if m > 0:
            left = max(left,Q(q-l,m))
        elif m < 0:
            right = min(right,Q(q-l,m))
        elif l <= q:
            return None
        if left >= right:
            return None
    return left,right


def verify(A, B, u, v, proof, *, free_caps=False):
    """Check sufficiency and minimality independently of the greedy choices."""
    K,L,rows,V = _task(A,B,u,v,free_caps)
    if (type(proof) is not Minimum or type(proof.rows) is not tuple
            or type(proof.excluded) is not tuple
            or not len(proof.rows) == len(proof.excluded) <= len(rows)):
        return False
    for row in proof.rows:
        if (type(row) is not tuple or len(row) != 3 or
                not all(type(t) is int and t > 0 for t in row)):
            return False
        a,b,c = row
        if any(a*p+b*q > c for p,q in V):
            return False
    if _outside(K,L,rows,proof.rows) is not None:
        return False
    intervals = []
    for point in proof.excluded:
        if (type(point) is not tuple or len(point) != 2 or
                not all(type(t) is int and 0 <= t <= cap
                        for t,cap in zip(point,(K,L)))):
            return False
        item = _interval(V,*point)
        if item is None:
            return False
        intervals.append(item)
    intervals.sort()
    return all(r <= s for (_,r),(s,_) in zip(intervals,intervals[1:]))


def minimum_scales(A, B, u, v, *, free_caps=False):
    """Realize a shortest list by modular tests at a normalized period height."""
    W,H,a,b = _board(A,B,u,v)
    if H % (a*b):
        raise ValueError("expected normalized height divisible by the tile area")
    tests = []
    for x,y,c in minimum(A,B,u,v,free_caps=free_caps).rows:
        z,w = Q(b*x,a*y),Q(b,a)
        scale = Scale(False,z.numerator,z.denominator,w.numerator,w.denominator)
        row = inequality(A,B,u,v,scale)
        if row.h*y != row.v*x or row.bound*y != row.v*c:
            raise ArithmeticError("modular support mismatch")
        tests.append(scale)
    return tuple(tests)
