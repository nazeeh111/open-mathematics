"""Grid certificates and a complete reader at the 15 by 37 rank ratio.

The verifier accepts arbitrary short lists of grids and vertically repeated
panels in the original five inputs. The search-free constructor serves the
special ratio in the paper. All computational proofs use integer arithmetic.
"""

from typing import NamedTuple

from crossing_times import _inputs, _plans
from reflected_crossings import increment_test


class Grid(NamedTuple):
    x: int
    y: int
    dx: int
    dy: int
    cols: int
    rows: int

    def tile(self, index):
        if type(index) is not int or not 1 <= index <= self.cols*self.rows:
            raise IndexError(index)
        j, i = divmod(index - 1, self.cols)
        return self.x + i*self.dx, self.y + j*self.dy, self.dx, self.dy


class Panel(NamedTuple):
    height: int
    copies: int
    grids: tuple


class Certificate(NamedTuple):
    transpose: bool
    panels: tuple

    def tile(self, index):
        """One-based query in the input units, after verification."""
        if type(index) is not int or index < 1:
            raise IndexError(index)
        start = 0
        i = index-1
        for h, copies, grids in self.panels:
            n = sum(g.cols*g.rows for g in grids)
            if i >= n*copies:
                i -= n*copies
                start += h*copies
                continue
            j, i = divmod(i, n)
            for grid in grids:
                if i < grid.cols*grid.rows:
                    x, y, w, v = grid.tile(i+1)
                    y += start + j*h
                    return (y,x,v,w) if self.transpose else (x,y,w,v)
                i -= grid.cols*grid.rows
        raise IndexError(index)


def verify(A, B, a, b, n, certificate):
    """Any list of panels can certify YES. No search or expansion is used."""
    if (not _inputs(A,B,a,b,n) or type(certificate) is not Certificate
            or len(certificate) != 2):
        return False
    flip, panels = certificate
    if type(flip) is not bool or type(panels) is not tuple:
        return False
    W,H = (B,A) if flip else (A,B)
    height = count = 0
    for panel in panels:
        if type(panel) is not Panel or len(panel) != 3:
            return False
        h, copies, grids = panel
        if type(h) is not int or type(copies) is not int or min(h,copies) <= 0:
            return False
        if type(grids) is not tuple:
            return False
        height += h*copies
        boxes = []
        for g in grids:
            if (type(g) is not Grid or len(g) != 6
                    or not all(type(i) is int for i in g)):
                return False
            x,y,w,v,c,r = g
            if (w,v) not in ((a,b),(b,a)) or min(c,r) <= 0:
                return False
            X,Y = x+w*c, y+v*r
            if not (0 <= x < X <= W and 0 <= y < Y <= h):
                return False
            for xx,yy,XX,YY in boxes:
                if x < XX and xx < X and y < YY and yy < Y:
                    return False
            boxes.append((x,y,X,Y))
            count += copies*c*r
    return height <= H and count == n


class Bounds(NamedTuple):
    q: int
    L: int
    gR: int
    gT: int
    stack_grids: int | None
    sparse_grids: int
    gap_rectangles: int
    complementary_grids: int


def bounds(A, B, a, b, n):
    """Conditional upper bounds on witness sizes, without testing placement."""
    from math import gcd
    if not _inputs(A,B,a,b,n):
        raise ValueError("five positive integers required")
    for plan, _ in _plans(A,B,a,b,n):
        W,H,x,y,d,e,m,v,Z,R,T,*_ = plan
        q = -(-T//R)
        L = min(R*m,T*v)
        g = gcd(m,v)
        r,u = d*R,d*T
        stack = None
        if increment_test(R,m,v,e,y):
            stack = g*(R+T) + 2*q*g*g*R*T
        sparse = L*(1 + q*(q*r-u+1))
        gaps = min(R*m*u,T*v*r)
        other = 4*(1+sparse+gaps)
        yield plan, Bounds(q,L,g*R,g*T,stack,sparse,gaps,other)


# One initial type (1 for tall) followed by the switch labels.
_PATHS = {
    "A": (0, 37),
    "B": (0, 22, 37),
    "C": (0, 25, 40),
    "D": (0, 26, 41),
    "E": (0, 7, 22),
    "F": (0, 28, 43),
    "G": (0, 9, 24),
    "H": (0, 30, 45),
    "I": (0, 11, 26),
    "J": (0, 12, 27),
    "K": (0, 15, 30),
    "L": (1, 7, 26, 22, 40),
    "M": (1, 9, 28, 25, 24, 22, 41),
    "N": (1, 11, 30, 25, 24, 22, 41),
    "O": (1, 11, 30, 28, 27, 22, 41),
    "P": (1, 11, 30, 28, 27, 24, 43),
    "Q": (1, 12, 30, 26, 45),
    "R": (1, 15),
}
_WORD = "AAABEBBAALIECBBALNKIGDCBAMPRKJIFDBOQRKKJHDQRRKKHKRRR"
_EVENTS = (15, 12, 11, 30, 9, 28, 27, 7, 26, 45, 25, 24, 43, 22, 41, 40, 37)


def _runs():
    """Each output is (band, tall rank, tall, left cut, right cut)."""
    first = 0
    prefix = {h: 0 for h in _EVENTS}
    for k, letter in enumerate(_WORD):
        tall, *switches = _PATHS[letter]
        rank = first
        first += tall
        phase = 0
        left = (0,0,0)
        for h in _EVENTS:
            if not prefix[h] and h not in switches:
                continue
            j = h-phase if tall else phase
            ell = (h+14)//15
            right = ell, 15*ell-h, j
            yield k,rank,tall,left,right
            left = right
            rank -= prefix[h]
            if h in switches:
                prefix[h] += 2*tall - 1
                phase = h-phase
                tall = 1-tall
        yield k,rank,tall,left,(4,8,15)


def _witness(plan):
    W,H,a,b,d,e,m,v,Z,R,T,g,flip,_ = plan
    step = a*b - R*d*Z

    def coord(cut):
        l,f,j = cut
        return l*step + f*d*Z - j*d

    grids = []
    for k,rank,tall,left,right in _runs():
        x,y = coord(left), k*v*b + rank*e
        dx,dy,rows = (b,a,m) if tall else (a,b,v)
        cols, rem = divmod(coord(right)-x,dx)
        if rem or cols < 0:
            raise ArithmeticError("invalid cut")
        if cols:
            grids.append(Grid(g*x,g*y,g*dx,g*dy,cols,rows))
    return Certificate(flip,(Panel(g*H,1,tuple(grids)),))


def decide(A, B, a, b, n, *, fractional=False):
    """Return a valid packing, False for exclusion, or None outside coverage."""
    if not _inputs(A,B,a,b,n) or type(fractional) is not bool:
        raise ValueError("five positive integers and optional Boolean required")
    for plan, strict in _plans(A,B,a,b,n):
        if (plan.R,plan.T) != (15,37):
            continue
        if plan.a*plan.b < 19*plan.d*plan.Z:
            if strict or not fractional:
                return False
            continue
        certificate = _witness(plan)
        if not verify(A,B,a,b,n,certificate):
            raise ArithmeticError("failed internal packing check")
        return certificate
    return None
