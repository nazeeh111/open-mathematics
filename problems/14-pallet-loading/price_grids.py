"""At most five grids below the two-product upper bound.

The units are the physical lengths in the five original inputs.
A record may exhibit a lower bound even outside the sharpness condition.
Use decide for a three-valued decision about the requested count.
"""
from fractions import Fraction
from math import gcd
from typing import NamedTuple


class Grid(NamedTuple):
    x: int
    y: int
    width: int
    height: int
    columns: int
    rows: int

    @property
    def count(self):
        return self.columns*self.rows

    @property
    def right(self):
        return self.x+self.width*self.columns

    @property
    def top(self):
        return self.y+self.height*self.rows


class Packing(NamedTuple):
    upper: Fraction
    grids: tuple[Grid, ...]

    @property
    def count(self):
        return sum(g.count for g in self.grids)

    @property
    def sharp(self):
        return self.count==int(self.upper)

    def tile(self,i):
        if type(i) is not int or not 0<=i<self.count:
            raise IndexError('tile outside packing')
        for g in self.grids:
            if i<g.count:
                j,k = divmod(i,g.columns)
                return g.x+k*g.width,g.y+j*g.height,g.width,g.height
            i -= g.count
        raise ArithmeticError('incorrect packing count')


def _upper(W,H,a,b):
    if W%b or H%b:
        return None
    x,y = W%a,H%a
    if x and y and min(W,H)//b<a//gcd(a,b):
        return None
    return Fraction(W*H-min(x*y,(a-x)*(a-y)),a*b)


def _grids(W,H,a,b,central):
    A = a//gcd(a,b)
    K,L = W//b,H//b
    x,z = (K%A)*b,(L%A)*b
    y,w = (K-A)*b,(L-A)*b
    if central:
        boxes = [Grid(0,0,a,b,(W-y)//a,z//b),
                 Grid(W-y,0,b,a,y//b,(H-w)//a),
                 Grid(x,H-w,a,b,(W-x)//a,w//b),
                 Grid(0,z,b,a,x//b,(H-z)//a)]
        i,j,u,v = x,z,W-y-x,H-w-z
    else:
        boxes = [Grid(x,0,a,b,(W-x)//a,H//b),
                 Grid(0,z,b,a,x//b,(H-z)//a)]
        i,j,u,v = 0,0,x,z
    last = max((Grid(i,j,b,a,u//b,v//a),
                Grid(i,j,a,b,u//a,v//b)),key=lambda g:g.count)
    return tuple(boxes+[last]) if last.count else tuple(boxes)


def verify(W,H,x,y,n,plan):
    """Check physical tiles and the upper bound. Compare n separately."""
    if any(type(v) is not int or v<=0 for v in (W,H,x,y,n)):
        raise ValueError('five positive integers required')
    if type(plan) is not Packing or len(plan)!=2 or type(plan.upper) is not Fraction:
        return False
    if type(plan.grids) is not tuple or not 1<=len(plan.grids)<=5:
        return False
    for i,g in enumerate(plan.grids):
        if type(g) is not Grid or len(g)!=6 or any(type(z) is not int for z in g):
            return False
        if (min(g.x,g.y)<0 or min(g.columns,g.rows)<1 or g.right>W or g.top>H
                or (g.width,g.height) not in ((x,y),(y,x))):
            return False
        for z in plan.grids[:i]:
            if g.x<z.right and z.x<g.right and g.y<z.top and z.y<g.top:
                return False
    return (plan.upper in (_upper(W,H,x,y),_upper(W,H,y,x))
            and plan.count<=plan.upper)


def bounds(W,H,x,y,n):
    """Compute the matching construction when the corollary applies."""
    if any(type(v) is not int or v<=0 for v in (W,H,x,y,n)):
        raise ValueError('five positive integers required')
    for a,b in ((x,y),(y,x)):
        p = _upper(W,H,a,b)
        if p is None:
            continue
        if not W%a:
            grids = (Grid(0,0,a,b,W//a,H//b),)
        elif not H%a:
            grids = (Grid(0,0,b,a,W//b,H//a),)
        else:
            sign = W%a+H%a-a
            candidates = (_grids(W,H,a,b,c) for c in (False,True)
                          if (sign>=0 if c else sign<=0))
            grids = max(candidates,key=lambda G:sum(g.count for g in G))
        plan = Packing(p,grids)
        if not verify(W,H,x,y,n,plan):
            raise ArithmeticError('grid or price verification failed')
        return plan
    return None


def decide(W,H,x,y,n):
    p = bounds(W,H,x,y,n)
    if p is None:
        return None
    if n<=p.count:
        return True
    return False if n>p.upper else None
