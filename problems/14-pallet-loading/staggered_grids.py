"""Indexed staggered grids on multiples of the long tile side.

In this file the board is (K*a+t)*b by (J*a+s)*b and s*t = m*a+q.
There is one arithmetic record even when q, the number of vertical
levels and the number of returns are all large.
"""
from cyclic import Grid
from paired_crossings import Pair
from thin import floor_sum


def _find(size, count, index):
    """Index and local offset in a list with the given prefix counts."""
    lo, hi = 0, size
    while hi-lo > 1:
        mid = (lo+hi)//2
        if count(mid) <= index:
            lo = mid
        else:
            hi = mid
    return lo, index-count(lo)


def _tile(index, x, y, w, h, columns):
    row, col = divmod(index, columns)
    return Grid(x+col*w, y+row*h, w, h, 1, 1)


class Staggered:
    """The construction uses the least number of returns for this rule."""
    def __init__(self, a, d, s, t, K):
        if not (1 <= s < a and 1 <= t < a and K >= 1 and d >= 1):
            raise ValueError("invalid lengths")
        m, q = divmod(s*t, a)
        if K == 1 or not 1 <= q < min(m, a-s, a-t) or m > d*q:
            raise ValueError("outside the staggered construction")
        self.a, self.d, self.s, self.t, self.K = a, d, s, t, K
        self.stack = 1
        self.b = b = d*a+1
        self.m, self.q = m, q
        self.k, self.p = divmod(m, q)
        self.width = (K*a+t)*b
        self.excess = N = max(0, (m+q-1)//q-K)
        self.returns = R = (N+K-2)//(K-1) if N else 0
        if R >= K:
            raise ValueError("order the period counts first")
        h = N*a//t+1 if N else 0
        self.cut = h*q
        self.base = h*t
        self.small = self.k*a+1-self.base
        self.height = ((R+1)*a+s)*b
        self.count = (self.width*self.height-q*b)//(a*b)

    def before(self, i):
        """Number of completed returns before layer i."""
        if i > self.cut:
            return self.returns
        v = max(0, ((i-1)//self.q*self.t-1)//self.a)
        return v//(self.K-1)

    def F(self, i, j):
        if i <= self.cut:
            return i*self.t*j//self.q
        z = self.small*j + self.a*min(j, self.p)
        return self.base*j+(i-self.cut)*z//(self.s-self.cut)

    def sum_f(self, i, n):
        """Sum F(i,j) for j in range(n)."""
        if i <= self.cut:
            return floor_sum(n, self.q, i*self.t, 0)
        p = min(n, self.p)
        step, v = i-self.cut, self.s-self.cut
        c = step*(self.small+self.a)
        return (self.base*n*(n-1)//2 + floor_sum(p, v, c, 0)
                + floor_sum(n-p, v, step*self.small, p*c))

    def stock(self, i, n):
        """Prefix of the vertical counts before subtracting returns."""
        if i == self.s:
            return (self.k*n+min(self.p, n))*self.b
        return self.d*self.F(i, n)

    def waste(self, i):
        return i*self.t*self.b-self.a*self.stock(i, self.q)

    def layer(self, i):
        return _Layer(self, i)

    def _horizontal(self, index, old, new):
        a, b, d, W, q = self.a, self.b, self.d, self.width, self.q
        y = old.y+self.stack*b if old else 0

        def prefix(n):
            r = new.sums(n, False) if new else W*n
            l = old.sums(n, True) if old else 0
            return (r-l)//b*d

        if not new and index >= prefix(q):
            return _tile(index-prefix(q), 0, y+q*(d*a), b, a, W//b)
        j, local = _find(q, prefix, index)
        left = old.edge(j, True) if old else 0
        right = new.edge(j, False) if new else W
        return _tile(local, left, y+j*(d*a), b, a, (right-left)//b)

    def _return(self, index, old, new):
        a, b, d, W, q = self.a, self.b, self.d, self.width, self.q
        y = old.y+self.stack*b
        right = self.stock(old.i, 1)-old.offset
        left = right+old.offset-new.offset
        end = right*a+self.t*b
        if index < left*a:
            return _tile(index, 0, y+q*(d*a), a, b, left)
        index -= left*a
        if index < W-end:
            return _tile(index, end, y, a, b, (W-end)//a)
        index -= W-end
        start = left*a

        def profile(layer, side, n):
            lo, hi = 0, q
            while lo < hi:
                mid = (lo+hi)//2
                if layer.edge(mid, side) > start+n*b:
                    lo = mid+1
                else:
                    hi = mid
            tail = layer.sums(q, side)-layer.sums(lo, side)-(q-lo)*start
            return lo, lo*n+tail//b

        def prefix(n):
            return n*b+d*(profile(new, False, n)[1]-profile(old, True, n)[1])

        col, row = _find((end-start)//b, prefix, index)
        floor = y+profile(old, True, col)[0]*(d*a)
        return Grid(start+col*b, floor+row*a, b, a, 1, 1)

    def read(self, index):
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        a, b, q = self.a, self.b, self.q
        last = self.layer(self.s)
        if index >= last.total(True):
            return self._horizontal(index-last.total(True), last, None)
        low, high = 0, self.s
        while high-low > 1:
            mid = (low+high)//2
            if self.layer(mid).total(True) <= index:
                low = mid
            else:
                high = mid
        new = self.layer(high)
        if index < new.total(False):
            old = self.layer(low) if low else None
            if old:
                index -= old.total(True)
                if new.offset != old.offset:
                    return self._return(index, old, new)
            return self._horizontal(index, old, new)

        def prefix(n):
            if not n:
                return 0
            width = self.width+new.sums(n-1, True)-new.sums(min(n,q), False)
            return width//a*self.stack

        j, local = _find(q+1, prefix, index-new.total(False))
        col, row = divmod(local, self.stack)
        return Grid(new.edge(j, False)+col*a, new.y+j*(self.d*a)+row*b, a, b, 1, 1)


class _Layer:
    """The right and left boundaries of a layer and sums of prefixes."""
    def __init__(self, plan, i):
        r = plan.before(i)
        self.p, self.i = plan, i
        self.offset = min(plan.excess, r*(plan.K-1))*plan.b
        self.y = ((i-1)*plan.stack+r*plan.a)*plan.b

    def sums(self, n, left):
        p, i = self.p, self.i
        horiz = n*p.t-p.sum_f(i, n+left)+p.sum_f(i-1, n+left)
        vert = p.stock(i-1+left, n)-self.offset*n
        return horiz*p.b+vert*p.a

    def edge(self, j, left):
        if j == self.p.q:
            return 0
        p, i = self.p, self.i
        h = p.t-p.F(i, j+left)+p.F(i-1, j+left)
        row = i-1+left
        v = p.stock(row, j+1)-p.stock(row, j)-self.offset
        return h*p.b+v*p.a

    def total(self, left):
        p = self.p
        area = p.width*(self.y+left*p.stack*p.b)+(p.d*p.a)*self.sums(p.q, left)
        return (area-p.waste(self.i-1+left))//(p.a*p.b)

def can_enlarge(a, d, s, t, q):
    """Test the enlarged odd family. Here s is the width residue."""
    if q < 1 or a % q or t % q:
        return False
    A, U = a//q, (a-t)//q
    g = A-s-1
    return U >= 5 and U % 2 == 1 and g >= 8 and A == (g+1)*U-1 and d >= 2*U


class Enlarged:
    """The odd paired construction with a block of q rows at a marker.

    Unlike Staggered, this part uses the order of the original walls.
    """
    def __init__(self, a, d, s, t):
        q = s*t % a
        if not can_enlarge(a, d, s, t, q):
            raise ValueError("outside the enlarged odd family")
        self.a, self.b, self.q = a, d*a+1, q
        self.pair = w = Pair(a//q, d, s, t//q)
        self.width = (a+s)*self.b
        self.height = (w.u*a+t)*self.b
        self.count = (self.height*(a+s)-q)//a

    def mark(self, i):
        return self.q*((i+1)*self.b-1)

    def locate(self, i, tag, rank):
        x = 0
        for name, size, start, shift in self.pair.word(i):
            if name == tag and start <= rank < start+size:
                j = rank-start
                if tag == "R":
                    j = size-1-j
                return x+j*self.b, self.q*shift
            x += size*(self.a if name in ("E", "L") else self.b)
        raise ArithmeticError("missing enlarged column")

    def read(self, index):
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        a, b, q, w = self.a, self.b, self.q, self.pair
        if index < self.height:
            layer, rank = divmod(index, b)
            if rank >= w.b:
                return Grid(self.width-(b-rank)*a, layer*b, a, b, 1, 1)
            i = min(w.last, layer//q-1)
            y = self.mark(i)+(layer-(i+1)*q)*b
            x = 0
            for name, size, _, _ in w.word(i):
                if name in ("E", "L"):
                    if rank < size:
                        return Grid(x+rank*a, y+q*(name == "L"), a, b, 1, 1)
                    rank -= size
                    x += size*a
                else:
                    x += size*b
            raise ArithmeticError("missing enlarged vertical position")
        index -= self.height
        for tag, width in w.widths.items():
            end = -w.u if tag in ("A", "B") else w.t
            rows = (self.height-q*end)//a
            if index >= width*rows:
                index -= width*rows
                continue
            line, rank = divmod(index, width)
            lo, hi = -1, w.last+1
            while hi-lo > 1:
                mid = (lo+hi)//2
                _, shift = self.locate(mid-1, tag, rank)
                if (self.mark(mid)-1-shift)//a+1 <= line:
                    lo = mid
                else:
                    hi = mid
            x, shift = self.locate(lo, tag, rank)
            return Grid(x, line*a+shift, b, a, 1, 1)
        raise ArithmeticError("missing enlarged horizontal tile")
