"""Orientation counts and grid certificates for one rectangular hole.

The horizontal tiles have the longer side b along the first board axis.
A hole (x,y,w,h) has lower left corner (x,y) and dimensions w by h.
All input data are integers, including the coordinates of a specified
hole. Equal tile sides allow arbitrary orientation labels.

For one empty cell any dimensions and position are supported. For a
larger hole neither hole dimension may be divisible by a nonunit tile
side, after dividing by the common divisor when applicable. The reduction
for a common divisor requires the hole to be shorter on both axes.
Holes touching a boundary are allowed.
All outputs use the original dimensions. No search over cells or tiles.
"""
from dataclasses import dataclass
from itertools import product
from math import gcd


@dataclass(frozen=True)
class Spectrum:
    """Every integer first + j*step up to and including last is attainable."""
    first: int
    last: int
    step: int

    def __contains__(self, k):
        return (type(k) is int and self.first <= k <= self.last
                and (k-self.first) % self.step == 0)


@dataclass(frozen=True)
class Locations:
    """All origins in this class from the grid starting at the given hole.

    Add step*i and step*j to the two coordinates for 0 <= i < columns,
    0 <= j < rows. The count progression is the same at every origin.
    """
    hole: tuple
    step: int
    columns: int
    rows: int
    counts: Spectrum


@dataclass(frozen=True)
class Plan:
    """Grids have fields x,y,total width,total height,tile width,tile height."""
    hole: tuple
    grids: tuple


def _sides(W,H,a,b):
    if any(type(t) is not int or t <= 0 for t in (W,H,a,b)):
        raise ValueError("expected positive integer dimensions")
    return min(a,b), max(a,b)


def _inside(W,H,hole):
    if type(hole) is not tuple or len(hole) != 4 or any(type(t) is not int for t in hole):
        return False
    x,y,w,h = hole
    return 0 <= x < x+w <= W and 0 <= y < y+h <= H


def _can_fill(D,a,b):
    return D >= b*((D*pow(b,-1,a)) % a)


def _edge_cut(W,H,w,h,a,b):
    """For a hole touching an edge, choose whole rows or whole columns."""
    if (W,H) == (w,h):
        return 'empty'
    if h < H and _can_fill(w,a,b):
        return 'columns'
    if w < W and _can_fill(h,a,b):
        return 'rows'
    return None


def _minimum(W,H,w,h,a,b,e,f):
    r = (e*w*pow(b,-1,a)) % a
    s = (f*h*pow(a,-1,b)) % b
    return r*((H-e*h)//a) + s*((W-f*w)//b - 2*(e != f)*r)


def spectrum(W,H,a,b,hole):
    """Return the full arithmetic progression for this hole, or None.

    Unsupported larger holes raise ValueError. Supplying an invalid
    coordinate or malformed dimensions also raises ValueError.
    """
    a,b = _sides(W,H,a,b)
    if not _inside(W,H,hole):
        raise ValueError("expected an integral rectangular hole inside the board")
    x,y,w,h = hole
    L,R,D,U = x,W-x-w,y,H-y-h
    if (W,H) == (w,h):
        return Spectrum(0,0,1)
    g = gcd(a,b)
    if g > 1:
        if w == h == 1:
            return None
        if w == W or h == H:
            raise ValueError("a noncoprime frame requires a shorter hole on both axes")
        if any(t%g for t in (W,H,x,y,w,h)):
            return None
        return spectrum(W//g,H//g,a//g,b//g,tuple(t//g for t in hole))
    if any(not (w%m and h%m) for m in (a,b) if m > 1):
        raise ValueError("hole dimensions outside the supported frame conditions")
    if not min(L,R,D,U) and not _edge_cut(W,H,w,h,a,b):
        return None

    A = a*b
    n,rem = divmod(W*H-w*h,A)
    if rem or not all(_can_fill(t,a,b) for t in (L,R,D,U)):
        return None

    def sign(m):
        if not any(t%m for t in (L+w,R+w,D+h,U+h)):
            return -1
        if not any(t%m for t in (L,R,D,U)):
            return 1
        return None

    e,f = sign(a),sign(b)
    if not e or not f:
        return None
    first = _minimum(W,H,w,h,a,b,e,f)
    last = n-_minimum(H,W,h,w,a,b,e,f)
    if not (0 <= first <= last <= n and (last-first)%A == 0):
        raise ArithmeticError("inconsistent orientation bounds")
    return Spectrum(first,last,A)


def hole_classes(W,H,a,b,w=1,h=1):
    """Return at most two grids of admissible locations with their spectra.

    The hole may touch a boundary. Larger holes must satisfy the
    frame conditions in the module docstring.
    """
    a,b = _sides(W,H,a,b)
    if any(type(t) is not int or t <= 0 for t in (w,h)):
        raise ValueError("expected positive integral hole dimensions")
    if w>W or h>H:
        return ()
    if (W,H)==(w,h):
        return (Locations((0,0,w,h),1,1,1,Spectrum(0,0,1)),)
    g = gcd(a,b)
    if g > 1:
        if w == h == 1:
            return ()
        if w == W or h == H:
            raise ValueError("a noncoprime frame requires a shorter hole on both axes")
        if any(t%g for t in (W,H,w,h)):
            return ()
        reduced = hole_classes(W//g,H//g,a//g,b//g,w//g,h//g)
        return tuple(Locations(tuple(g*t for t in c.hole),g*c.step,
                               c.columns,c.rows,c.counts) for c in reduced)
    if any(not (w%m and h%m) for m in (a,b) if m>1):
        raise ValueError("hole dimensions outside the supported frame conditions")
    A = a*b
    if (W*H-w*h) % A:
        return ()
    edges = _edge_cut(W,H,w,h,a,b)

    def shifts(m):
        return [i for i in range(2) if (m != 1 or i == 1)
                and (W+(2*i-1)*w)%m == (H+(2*i-1)*h)%m == 0]

    def least(t,i,j):
        # First allowed margin congruent to -i*t mod a and -j*t mod b.
        z = (-i*t + a*(((i-j)*t*pow(a,-1,b)) % b)) % A
        if (not z and not edges) or not _can_fill(z,a,b):
            z += A
        return z

    ans = []
    for i,j in product(shifts(a),shifts(b)):
        x,y = least(w,i,j),least(h,i,j)
        if 2*x+w > W or 2*y+h > H:
            continue
        gap = (x,y,w,h)
        counts = spectrum(W,H,a,b,gap)
        if counts is None:
            raise ArithmeticError("a predicted class is empty")
        ans.append(Locations(gap,A,1+(W-w-2*x)//A,1+(H-h-2*y)//A,counts))
    return tuple(ans)


def _grids(W,H,a,b,gap,need):
    """Fill the four arms, spending exactly need free ab-squares on H."""
    x,y,w,h = gap
    A = a*b
    grids = []

    def grid(X,Y,C,D,s,t):
        if C and D:
            grids.append((X,Y,C,D,s,t))

    def spend(capacity):
        nonlocal need
        used = min(need,capacity)
        need -= used
        return used

    def pure(X,Y,C,D,horizontal):
        # Use the pure orientation outside a staircase of whole squares.
        s,t = (b,a) if horizontal else (a,b)
        u,v = C//A,D//A
        capacity = u*v
        across = spend(capacity)
        switched = capacity-across if horizontal else across
        if not switched:
            grid(X,Y,C,D,s,t)
            return
        rows,extra = divmod(switched,u)
        # Top rows, a possible partial row, then the rest.
        top = Y+D-A*rows
        grid(X,top,C-u*A,rows*A,s,t)
        grid(X+C-u*A,top,u*A,rows*A,t,s)
        if extra:
            top -= A
            grid(X,top,C-extra*A,A,s,t)
            grid(X+C-extra*A,top,extra*A,A,t,s)
        grid(X,Y,C,top-Y,s,t)

    def bands(X,Y,C,D):
        # Along the side with the filling sum, put the mandatory H
        # and V bands at opposite ends. Only one band can be mixed.
        rows = C%A == 0
        fixed,along = (C,D) if rows else (D,C)
        s,t = (a,b) if rows else (b,a)
        low = s*((along*pow(s,-1,t)) % t)
        high = t*((along*pow(t,-1,s)) % s)
        steps = (along-low-high)//A
        full,extra = divmod(spend(steps*(fixed//A)),fixed//A)
        split = low+full*A
        tail = split + A*bool(extra)
        if rows:
            grid(X,Y,C,split,b,a)
            if extra:
                grid(X,Y+split,extra*A,A,b,a)
                grid(X+extra*A,Y+split,C-extra*A,A,a,b)
            grid(X,Y+tail,C,D-tail,a,b)
        else:
            grid(X,Y,split,D,b,a)
            if extra:
                grid(X+split,Y,A,extra*A,b,a)
                grid(X+split,Y+extra*A,A,D-extra*A,a,b)
            grid(X+tail,Y,C-tail,D,a,b)

    R,U = W-x-w,H-y-h
    if (W,H)==(w,h):
        return ()
    if a>1 and not min(x,y,R,U):
        # The two positive corner signs make every margin a multiple of A.
        if _edge_cut(W,H,w,h,a,b)=='columns':
            arms = ((0,0,x,H),(x+w,0,R,H),(x,0,w,y),(x,y+h,w,U))
        else:
            arms = ((0,0,W,y),(0,y+h,W,U),(0,y,x,h),(x+w,y,R,h))
    else:
        arms = ((0,0,x+w,y),(x+w,0,R,y+h),(x,y+h,R+w,U),(0,y,x,U+h))
    other = []
    for X,Y,C,D in arms:
        if not C or not D:
            continue
        if a == b:
            grid(X,Y,C,D,a,b)
        elif C%b == D%a == 0:
            # Spend on naturally horizontal arms first.
            pure(X,Y,C,D,True)
        elif C%a == D%b == 0:
            other.append((X,Y,C,D))
        else:
            bands(X,Y,C,D)
    for arm in other:
        pure(*arm,False)
    if need and a != b:
        raise ArithmeticError("unallocated horizontal count")
    return tuple(grids)


def pack(W,H,a,b,k,hole=None):
    """Construct exactly k long-horizontal tiles and fill the rest vertically.

    If no hole is specified, leave one chosen unit cell empty. Return
    None for a supported instance with no placement, else a Plan.
    """
    a,b = _sides(W,H,a,b)
    if type(k) is not int or k < 0:
        raise ValueError("expected a nonnegative integer horizontal count")
    if hole is None:
        options = ((t.hole,t.counts) for t in hole_classes(W,H,a,b))
    else:
        options = ((hole, spectrum(W,H,a,b,hole)),)
    for gap,counts in options:
        if counts is None or k not in counts:
            continue
        g = gcd(a,b)
        if (W,H) == gap[2:]:
            grids = ()
        else:
            reduced = tuple(t//g for t in gap)
            tiles = _grids(W//g,H//g,a//g,b//g,reduced,(k-counts.first)//counts.step)
            grids = tuple(tuple(g*t for t in grid) for grid in tiles)
        plan = Plan(gap,grids)
        if not verify(W,H,a,b,k,plan,hole):
            raise ArithmeticError("invalid grid construction")
        return plan
    return None


def verify(W,H,a,b,k,plan,hole=None,*,max_grids=10):
    """Geometry-only verification. The arithmetic criterion is never called."""
    if (any(type(t) is not int or t <= 0 for t in (W,H,a,b))
            or type(k) is not int or k < 0 or type(plan) is not Plan
            or type(max_grids) is not int or type(plan.grids) is not tuple
            or len(plan.grids) > max_grids
            or not _inside(W,H,plan.hole)):
        return False
    a,b = min(a,b),max(a,b)
    x,y,w,h = plan.hole
    if hole is None:
        if w != 1 or h != 1:
            return False
    elif not _inside(W,H,hole) or plan.hole != hole:
        return False
    occupied = [(x,y,x+w,y+h)]
    area,horizontal = w*h,0
    for grid in plan.grids:
        if (type(grid) is not tuple or len(grid) != 6
                or any(type(t) is not int for t in grid)):
            return False
        x,y,C,D,s,t = grid
        if (not (0 <= x < x+C <= W and 0 <= y < y+D <= H)
                or (s,t) not in ((a,b),(b,a)) or C%s or D%t):
            return False
        if any(x < X1 and X < x+C and y < Y1 and Y < y+D
               for X,Y,X1,Y1 in occupied):
            return False
        occupied.append((x,y,x+C,y+D))
        area += C*D
        if s == b:
            horizontal += (C//s)*(D//t)
    return area == W*H and (k <= horizontal if a == b else k == horizontal)
