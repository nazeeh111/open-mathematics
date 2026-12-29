"""All-scale sample maxima for pallet loading.

The horizontal count k always uses the longer tile side as its width.
Both choices of unit length must accept this same k. A surviving count
passes a necessary condition and need not give a packing.

The search uses at most three five-variable integer programs, with exact
integer coefficients. It never scans an interval of orientation counts.
"""
from dataclasses import dataclass
from fractions import Fraction

from cyclic import normalized
from integer_strip import _locate
from sample_lattice import lattice_point
from three import floor_hull


@dataclass(frozen=True)
class _Wall:
    base: int
    slope: int
    bends: tuple
    steps: tuple
    first: tuple


def _wall(W, u, v):
    """Support at each bend and through the first unit interval.

    A bend (z,x,d) means X(z/d) = x/d. A first-interval row (z,i,j)
    means z*K <= i*C_P + j*C_{P+1}. At X=P+1 use the largest
    active slope, including when the crossing is itself a bend.
    """
    P = W//u
    hull = floor_hull(-v, W, u, W//v)
    bends = [(0, P, 1)]
    steps = []
    first = []
    slope = None
    for (s,i), (r,h) in zip(hull, hull[1:]):
        z, d = i-h, r-s
        if not z:
            continue
        x = i*d + s*z
        bends.append((z, x, d))
        steps.append(s)
        t = x-P*d
        if t < d:
            first.append((z, d-t, t))
        elif t > d and slope is None:
            slope, intercept = s, i
    if slope is None:
        slope, intercept = hull[-1]
    first.append((P+1-intercept, 0, slope))
    return _Wall(P, slope, tuple(bends), tuple(steps), tuple(first))


def _heights(x, y, K, J):
    """Maximize the two integer heights separately on the selected axis."""
    c, e = (min((p*Y-J*w)//d for w,Y,d in y.bends)
            for p in (x.base, x.base+1))
    if all(z*K <= i*c+j*e for z,i,j in x.first):
        return c, e
    return None


def _restrict(x, y, n, lo, hi):
    """Project the real height inequalities onto the integer count K.

    The minimizing bend of p*Y(w)-J*w changes when J reaches p times
    a support slope. Merge the two ordered lists for p=P and p=P+1.
    This saves running an integer program on most short intervals.
    """
    P = x.base
    r = s = 0
    last = len(y.steps)
    while True:
        w,Y,d = y.bends[r]
        v,Z,e = y.bends[s]
        for z,i,j in x.first:
            a = z*d*e - i*e*w - j*d*v
            b = i*e*(P*Y-n*w) + j*d*((P+1)*Z-n*v)
            if a > 0:
                hi = min(hi, b//a)
            elif a < 0:
                lo = max(lo, -(-b//a))
            elif b < 0:
                return 1, 0
        if lo > hi or r == s == last:
            return lo, hi
        if s == last or (r < last and P*y.steps[r] <= (P+1)*y.steps[s]):
            r += 1
        else:
            s += 1


def _narrow(x, y, n, lo, hi):
    """Keep one integer height and allow the other to be real.

    This cheap necessary test uses the project's planar floor-sum solver.
    Each side lists upper bounds (a*K+b)/d on the height or its negative.
    A failed planar query discards a whole interval of orientation counts.
    """
    def edge(left, right, sides):
        while left < right:
            mid = (left+right)//2
            pt = _locate(0, left, mid, [], sides)
            if pt is None:
                left = mid+1
            else:
                right = pt[0]
        return left

    P = x.base
    for p in (P, P+1):
        if hi-lo <= 2:
            break
        top = [(w,p*Y-w*n,d,0) for w,Y,d in y.bends]
        bottom = [(0,0,1,0)]
        for z,i,j in x.first:
            if p != P:
                i,j = j,i
            if i:
                # z*K <= i*height + j*other. Substitute a real upper
                # bound for the other height to bound -height.
                other = 2*P+1-p
                bottom.extend((j*w-z*d, j*(other*Y-w*n), i*d, 0)
                              for w,Y,d in y.bends)
        for side in (top, bottom):
            side.sort(key=lambda row: Fraction(row[0],row[2]), reverse=True)
        lo = edge(lo, hi, (top,bottom))
        reflected = [[(-a,b,d,0) for a,b,d,_ in reversed(side)]
                     for side in (top,bottom)]
        hi = -edge(-hi, -lo, reflected)
    return lo, hi


def _rows(x, y, n, rev, index):
    """A row (a,b,c,d,e,f) means a*k+b*h0+c*h1+d*h2+e*h3 <= f.

    K=k or n-k according to rev, and J=n-K. The selected heights
    lie on x. The other axis is their integer concave conjugate.
    """
    def row(a, b, c, rhs):
        if rev:
            a, rhs = -a, rhs-a*n
        pair = (b,c,0,0) if index == 0 else (0,0,b,c)
        return (a, *pair, rhs)

    yield row(0, -1, 0, 0)
    yield row(0, 1, -1, -y.base)
    for z,i,j in x.first:
        yield row(z, -i, -j, 0)
    for w,Y,d in y.bends:
        yield row(-w, d, 0, x.base*Y-w*n)
        yield row(-w, 0, d, (x.base+1)*Y-w*n)


@dataclass(frozen=True)
class _Board:
    horizontal: int
    vertical: int
    area: int
    systems: tuple

    def accepts(self, n, k):
        l = n-k
        if n > self.area or k > self.horizontal or l > self.vertical:
            return False
        for x,y in self.systems:
            if k <= x.slope*y.base:
                heights = _heights(x, y, k, l)
            elif l <= y.slope*x.base:
                heights = _heights(y, x, l, k)
            else:
                return False
            if heights is None:
                return False
        return True

    def programs(self, n):
        """Rows in five variables on each of at most three disjoint intervals."""
        lo, hi = max(0, n-self.vertical), min(n, self.horizontal)
        ends = {min(hi, x.slope*y.base) for x,y in self.systems}
        for end in sorted(ends | {hi}):
            if end < lo:
                continue
            rows = []
            left,right = lo,end
            for index,(x,y) in enumerate(self.systems):
                rev = lo > x.slope*y.base
                if rev:
                    x,y = y,x
                    v,w = _restrict(x, y, n, n-right, min(n-left, x.slope*y.base))
                    left,right = n-w,n-v
                else:
                    left,right = _restrict(x, y, n, left, right)
                if left > right:
                    break
                rows.extend(_rows(x, y, n, rev, index))
            if left <= right:
                yield left, right, rows
            lo = end+1

    def narrow(self, n, lo, hi):
        for x,y in self.systems:
            if lo <= x.slope*y.base:
                lo,hi = _narrow(x, y, n, lo, hi)
            else:
                v,w = _narrow(y, x, n, n-hi, n-lo)
                lo,hi = n-w,n-v
        return lo, hi

    def find(self, n):
        if n > self.area or n > self.horizontal+self.vertical:
            return None
        if n <= self.horizontal:
            return n
        if n <= self.vertical:
            return 0
        for lo,hi,rows in self.programs(n):
            # Each pass makes at most three direct probes. The optional
            # planar refinement costs two binary searches per height.
            # Skip it when a binary search would take over 16 steps.
            for step in range(3):
                for k in dict.fromkeys((lo, hi, (lo+hi)//2)):
                    if self.accepts(n, k):
                        return k
                if hi-lo <= 2 or hi-lo > 65535 or step == 2:
                    break
                new = self.narrow(n, lo, hi)
                if new == (lo,hi):
                    break
                lo,hi = new
            if hi-lo <= 2:
                continue
            point = lattice_point(_bounded(lo,hi,rows))
            if point is not None:
                k = point[0]
                if not (lo <= k <= hi and self.accepts(n, k)):
                    raise ArithmeticError("integer program disagrees with the sample test")
                return k
        return None


def _bounded(lo, hi, rows):
    return [(1,0,0,0,0,hi), (-1,0,0,0,0,-lo), *rows]


def _board(A, B, u, v, n):
    W,H,s,t,_ = normalized(A, B, u, v, n)
    a,b = sorted((s,t))
    h = (W//b)*(H//a)
    l = (W//a)*(H//b)
    if a == b or min(W,H) < b:
        return _Board(h, l, max(h,l), ())
    # Transposing the second system keeps k as the first count in both.
    systems = ((_wall(W,a,b), _wall(H,a,b)), (_wall(H,b,a), _wall(W,b,a)))
    return _Board(h, l, W*H//(a*b), systems)


def fits(A, B, u, v, n, k):
    """Whether this long-horizontal count passes both sample systems."""
    board = _board(A, B, u, v, n)
    if type(k) is not int or not 0 <= k <= n:
        raise ValueError("expected an integer orientation count in [0,n]")
    return board.accepts(n, k)


def split(A, B, u, v, n):
    """Return a surviving horizontal count, or None if all are excluded."""
    return _board(A, B, u, v, n).find(n)


def upper(A, B, u, v):
    """Largest total passing the joint test, with zero for an empty board."""
    board = _board(A, B, u, v, 1)
    lo = max(board.horizontal, board.vertical)
    hi = min(board.area, board.horizontal+board.vertical)
    if lo == hi or board.find(hi) is not None:
        return hi
    hi -= 1
    while lo < hi:
        mid = (lo+hi+1)//2
        if board.find(mid) is None:
            hi = mid-1
        else:
            lo = mid
    return lo
