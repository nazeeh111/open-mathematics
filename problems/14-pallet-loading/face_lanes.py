"""Minimum widths attained by scheduled rows of identical rectangles.

The public entry point is decide(W,H,a,b,n). It returns None outside
the stated promise. For a recognized request use .fits and .minimum.
A positive result provides .packet(lane,job), with indices starting at
zero. Coordinates are in the original units and supplied board order.
The separate row_boundary(W,H,a,b,p,q) tests attainment of a weighted
row bound at the supplied prices. It returns None for unattainability
and raises ValueError outside its domain.

The five-input reader recognizes either board orientation and either order of the
two tile lengths. It never lists all lanes or jobs.
"""

from dataclasses import dataclass
from math import gcd

from cyclic import Grid


def _cyclic(r, lane, j):
    i, odd = divmod(lane, 2)
    if not odd:
        return 2*i <= j < 2*i+r, i+int(j < 2*i)
    return not 2*i+1 <= j < 2*i+1+r, i+int(j < 2*i+1+r)


def _symmetric(r, lane, j):
    flip = lane > r
    if flip:
        lane, j = 2*r+1-lane, 2*r-1-j
    m = r//2
    if lane < r-1:
        wide, h = _cyclic(r, lane, 2*r-1-j)
    elif lane == r-1:
        wide, h = j >= r, m+int(j >= r+2)
    else:
        wide, h = j < r-1 or j == r, m+int(j >= r-1)+int(j >= r+1)
    return wide, r+2-h-int(wide) if flip else h


def _bcount(r, lane, j):
    i, odd = divmod(lane, 2)
    if not odd:
        return max(0, min(r, j-2*i))
    return min(j, 2*i+1)+max(0, j-2*i-1-r)


def _symmetric_count(r, lane, j):
    flip = lane > r
    if flip:
        lane, j = 2*r+1-lane, 2*r-j
    if lane < r-1:
        v = r-_bcount(r, lane, 2*r-j)
    elif lane == r-1:
        v = max(0, j-r)
    else:
        v = min(j, r-1)+int(j >= r+1)
    return r-v if flip else v


@dataclass(frozen=True)
class Schedule:
    """Rows in each lane have r copies of each packet, A and B."""

    r: int
    t: int
    short_wide: bool = False

    def __post_init__(self):
        if type(self.r) is not int or type(self.t) is not int or self.r < 2 or self.t < 1:
            raise ValueError("expected r >= 2 and t >= 1")
        if type(self.short_wide) is not bool:
            raise ValueError("expected a Boolean width order")

    @property
    def d(self):
        """Minimum number of extra widths."""
        if self.short_wide:
            return (self.t+1)//2
        return ((self.r+2)*self.t+2*self.r+1)//(2*self.r+2)

    def _block(self, lane):
        """Return symmetry flag, prior extra widths and local lane."""
        r, d = self.r, self.d
        part = r+2 if r%2 else r//2+1
        length = 2*r+2 if r%2 else r+1
        full, rest = divmod(d, part)
        q, i = divmod(lane, length)
        if q < full:
            return bool(r%2), q*part, i
        excess = full*part
        first = min(r//2+1, rest)
        if i >= 2*first-1:
            i -= 2*first-1
            excess += first
        return False, excess, i

    def at(self, lane, job):
        """Return (is_B, prior B count in lane, offset in extra widths)."""
        if not (type(lane) is int and 0 <= lane < self.t
                and type(job) is int and 0 <= job < 2*self.r):
            raise IndexError("invalid lane or packet index")
        if self.short_wide:
            h, odd = divmod(lane, 2)
            if odd:
                return job < self.r, min(job, self.r), h+int(job < self.r)
            return job >= self.r, max(0, job-self.r), h
        symmetric, left, i = self._block(lane)
        if symmetric:
            value, h = _symmetric(self.r, i, job)
            count = _symmetric_count(self.r, i, job)
        else:
            value, h = _cyclic(self.r, i, job)
            count = _bcount(self.r, i, job)
        return bool(value), count, left+h


@dataclass(frozen=True)
class Decision:
    """Output of decide. Minimum is on axis 0 (width) or 1 (height).

    When the result is negative the grid reader is disabled. The pair
    of integers p,q gives the primitive prices in the chosen direction.
    """

    W: int
    H: int
    a: int
    b: int
    n: int
    p: int
    q: int
    schedule: Schedule
    axis: int

    @property
    def minimum(self):
        u, v = self.q*self.b, self.p*self.a
        return self.schedule.t*min(u, v)+self.schedule.d*abs(u-v)

    @property
    def fits(self):
        return (self.W, self.H)[self.axis] >= self.minimum

    @property
    def horizontal(self):
        """Number with the longer side horizontal in the threshold layout."""
        k = self.schedule.r*self.schedule.t*self.q
        return k if self.axis == 0 else self.n-k

    def packet(self, lane, job):
        """One single-row grid, or a column of the transposed packing."""
        if not self.fits:
            raise ValueError("the requested count does not fit")
        is_B, count, offset = self.schedule.at(lane, job)
        u, v = self.q*self.b, self.p*self.a
        x = lane*min(u, v) + offset*abs(v-u)
        y = job*self.a + (self.b-self.a)*count
        w, h, cells = ((self.a, self.b, self.p) if is_B else
                       (self.b, self.a, self.q))
        if self.axis == 1:
            return Grid(y, x, h, w, 1, cells)
        return Grid(x, y, w, h, cells, 1)


def _height(H, a, b):
    r, slack = divmod(H, a+b)
    return r if r >= 2 and slack < min(b-a, a-r*(b-a)) else 0


def _next_width(a, b, p, q, t):
    """Width of the row of price pqt+1 with fewest wide-type tiles."""
    if p*a >= q*b:
        m, g, beta, delta = p, q, b, p*a-q*b
    else:
        m, g, beta, delta = q, p, a, q*b-p*a
    h = pow(-g, -1, m) if m > 1 else 1
    return t*g*beta+delta+(beta-h*delta)//m


def _threshold(W, H, a, b, n, axis):
    r = _height((H, W)[axis], a, b)
    if not r or n%r:
        return None
    total = n//r
    lo, rem = divmod(total*b, a+b)
    # Try the ceiling first. If both candidates pass, their widths agree
    # but their lane counts and orientation splits can differ.
    for P in range(lo+bool(rem), lo-1, -1):
        Q = total-P
        if not P or not Q:
            continue
        t = gcd(P, Q)
        p, q = P//t, Q//t
        plan = Schedule(r, t, p*a < q*b)
        result = Decision(W, H, a, b, n, p, q, plan, axis)
        if result.minimum <= _next_width(a, b, p, q, t):
            return result
    return None


def decide(W, H, a, b, n):
    """Evaluate a request for positive integers in the supplied board order."""
    if not all(type(v) is int and v > 0 for v in (W, H, a, b, n)):
        raise ValueError("expected five positive integers")
    a, b = sorted((a, b))
    if a == b:
        return None
    return _threshold(W, H, a, b, n, 0) or _threshold(W, H, a, b, n, 1)


def row_boundary(W, H, a, b, p, q):
    """Attain the row price bound if possible. Return None if impossible.

    After sorting a < b the row price of a width-a tile is q and that of a
    width-b tile is p. The prices are reduced by their gcd. Require W >= a
    and a height in the stated family. Equality uses the compacted height
    H0 = r*(a+b). The axes are never exchanged by this function.
    """
    if not all(type(v) is int and v > 0 for v in (W, H, a, b, p, q)):
        raise ValueError("expected six positive integers")
    a, b = sorted((a, b))
    r = _height(H, a, b)
    if not r or W < a:
        raise ValueError("outside the height family or width below one tile")
    div = gcd(p, q)
    p, q = p//div, q//div
    t = W//min(p*a, q*b)
    if not t or W >= _next_width(a, b, p, q, t):
        return None
    plan = Schedule(r, t, p*a < q*b)
    d = Decision(W, H, a, b, r*(p+q)*t, p, q, plan, 0)
    return d if d.fits else None
