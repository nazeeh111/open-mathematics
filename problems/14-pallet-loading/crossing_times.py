"""Time tests and indexed witnesses for the last width in pallet loading.

decide(A, B, a, b, n) returns a Certificate for YES, False for NO and
None when the arithmetic is inconclusive. Use fractional=True to require
that each NO also excludes fractional weight n. YES always gives actual
disjoint rectangles. Read a tile using plan.tile(index), starting at 1.
"""

from fractions import Fraction
from math import gcd
from typing import NamedTuple

from reflected_crossings import Packing, increment_test
from thin import floor_sum


def _ceil(x, y):
    return -(-x // y)


def _first(lo, hi, test):
    """First true index in [lo, hi), with hi as a sentinel."""
    while lo < hi:
        mid = (lo + hi) // 2
        if test(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def enough_time(q, R, z, d, num, den):
    """Necessary inequalities at spacing Lambda = num/den."""
    D = R - z
    J = (q - 1)*z // D
    if not J or num * J < z * den:
        return False
    if (q - 1) % D == 0:
        return True
    # h=1,...,q-2. Count j with h*d*z/J <= j <= h*d*Lambda.
    hi = floor_sum(q-2, den, d*num, d*num)
    lo = floor_sum(q-2, J, d*z, d*z-1)
    return hi > lo


def max_cut_cost(R, z, num, den):
    """Worst translate in Ordered crossings, Theorem 1.2."""
    D = R - z

    def cost(v):
        return _ceil(v * den, num)

    def total(a, b):
        return floor_sum(b-a+1, num, den, den*a+num-1)

    # D = left + full*z + right, 0 <= left,right < z.
    best = 0
    for full in (D//z, D//z-1):
        rest = D-full*z
        lo, hi = max(0, rest-z+1), min(rest, z-1)
        if full < 0 or lo > hi:
            continue
        s = total(lo, hi) + total(rest-hi, rest-lo)
        extra = int(s > (hi-lo+1)*cost(rest))
        best = max(best, full*cost(z) + cost(rest) + extra)
    return best


class _Block:
    """A translated block. All internal row and column indices start at zero."""

    def __init__(self, table, k):
        R, q, z = table.R, table.q, table.z
        self.R, self.q, self.z = R, q, z
        self.start, self.end = k*R, (k+1)*R
        self.l, self.h = self.start//z, (self.end-1)//z
        self.shared = int(k < z-1)   # The last row also met the preceding block.
        self.finish = self.l + int(k > 0)
        first = (self.l+1)*z - self.start
        self.step = table.cost(z)
        self.base = 1 + table.cost(first)
        left = min(first, R-z)
        full, right = divmod(R-z-left, z)
        self.last = 1 + table.cost(left) + full*self.step + table.cost(right)

    def level(self, i):
        if i == self.l:
            return 1
        if i == self.h:
            return self.last
        return self.base + (i-self.l-1)*self.step

    def partial(self, i):
        """Increments through the indicated row, strictly before the last."""
        return (i+1)*self.z - self.start

    def _sum(self, lo, hi):
        """Sum levels over rows lo,...,hi inclusive."""
        if lo > hi:
            return 0
        total = 0
        if lo == self.l:
            total += 1
            lo += 1
        if hi == self.h:
            total += self.last
            hi -= 1
        if lo <= hi:
            total += (hi-lo+1)*(self.level(lo)+self.level(hi))//2
        return total

    def _before(self, w):
        """Singletons through step w over rows entering at zero."""
        hi = self.h-self.shared
        m = _first(self.l, hi+1, lambda i: self.level(i) > w)
        return self._sum(self.l, m-1) - (m-self.l) + (hi-m+1)*w

    def _after(self, w):
        """Singletons through step w over finishing rows."""
        m = _first(self.finish, self.h+1, lambda i: self.level(i) >= w)
        return (m-self.finish)*w - self._sum(self.finish, m-1)

    def entry(self, i, pos):
        """Nonzero column support and row prefix at one local column."""
        l, h, R, q = self.l, self.h, self.R, self.q
        shared = i == h and self.shared
        u = max(0, (i+1)*self.z - self.end)
        v = min(self.z, (i+1)*self.z - self.start)
        level = self.level(i)
        prior = self.shared * (self.last-2)
        if pos < prior:
            return h, R, ((1+pos)*R-u if shared else 0)
        pos -= prior

        before = self._before(q)
        if pos < before:
            w = _first(1, q, lambda w: self._before(w) > pos)
            first = _first(l, h+1-self.shared, lambda j: self.level(j) > w)
            row = first + pos-self._before(w-1)
            taken = min(w-1, level-1) + int(first <= i < row)
            return row, R, (level-1)*R-u if shared else taken*R
        pos -= before

        if pos < h-l:
            row = l+pos
            prefix = (level-1)*R-u
            if l < i <= row:
                prefix += self.partial(i-1)
            if i < row:
                prefix += R-self.partial(i)
            return row, R-self.partial(row), prefix
        pos -= h-l

        w = _first(1, q+1, lambda w: self._after(w) > pos)
        row = self.finish + pos-self._after(w-1)
        prefix = level*R-v
        if i >= self.finish:
            prefix += R*(max(0, w-1-level) + int(i < row))
        return row, R, prefix


class TranslatedTable:
    """The translated table of Ordered crossings. No matrix is stored."""

    def __init__(self, R, T, num, den):
        self.R, self.T = R, T
        self.q = _ceil(T, R)
        self.z = self.q*R - T
        self.num, self.den = num, den

    def cost(self, t):
        return _ceil(t*self.den, self.num)

    def start(self, k):
        """Number of columns already written before block k."""
        if k < 0:
            return self.T
        if k == self.z-1:
            return 0
        h = ((k+1)*self.R-1)//self.z
        return (self.R-h-1)*self.q + k+2-self.z

    def cell(self, i, j):
        """One-based cell. Return entry, two exclusive prefixes, level and offset."""
        R, T, z, q = self.R, self.T, self.z, self.q
        if not (type(i) is type(j) is int and 1 <= i <= R and 1 <= j <= T):
            raise IndexError((i,j))
        i, j = i-1, j-1
        k = _first(0, z, lambda t: self.start(t) <= j)
        block = _Block(self, k)
        if i < block.l:
            return 0, 0, 0, 0, 0
        if i > block.h:
            return 0, T, R, q+1, z
        row, top, P = block.entry(i, j-self.start(k))
        if i < row:
            t, Q = 0, 0
        elif i == row:
            t, Q = top, 0
        elif i == row+1:
            t, Q = R-top, top
        else:
            t, Q = 0, R
        h = P+Q+t
        ell = _ceil(h, R)
        return t, P, Q, ell, ell*R-h


def drop_budget(z, d):
    """Least multiple of 1/d with twice its value plus its floor >= 2z-3."""
    L = _ceil(2*z-3,3)
    if d > 1 and z%3 == 2:
        return L-Fraction(d//2,d)
    return L


class BalancedTable:
    """Three layers at R=2z-1. A block uses only three or four active rows."""

    def __init__(self, z, d=1):
        if type(z) is not int or type(d) is not int or z < 6 or d < 1:
            raise ValueError("need integers z >= 6 and d >= 1")
        self.z, self.R, self.T = z, 2*z-1, 5*z-3
        self.L = drop_budget(z,d)
        self.shift = _ceil(2*z-3,3)-self.L
        self.h1, self.h2 = (2*self.L+1-z)//1, self.L//1+1

    def state(self, k):
        """The two offsets after k blocks. Zero in the first slot means at most one."""
        if k in (0,self.z):
            return 0,0
        if self.h1 < k <= self.h2:
            return 0,self.z-k
        total = self.z-k if k <= self.h1 else 2*self.z-k
        a = total//2 + (self.shift if total%2 else -self.shift)
        return a,total-a

    def start(self, k):
        """Number of columns before zero-based block k, or T at k=z."""
        A,B = self.state(k)
        active = int(A>0) + int(B>0)
        done = (k*self.R-A-B)//self.z
        return (done*self.T + (active*(active+1)//2)*self.R - A-B)//self.R

    def block(self, k):
        """Starting row, entering offsets and levels, prescribed levels and offsets."""
        z,R = self.z,self.R
        A,B = self.state(k)
        X,Y = self.state(k+1)
        bottom = R-(k*R-A-B)//z
        if A and X:
            return bottom-4, (0,0,A,B), (0,0,1,2), (1,2,2,3), (X,Y,z,z)
        if not X:
            X,Y = Y or z,z
        entering = (0,1,2) if A else (0,0,int(B>0))
        return bottom-3, (0,A,B), entering, (1,2,3), (X,Y,z)

    def cell(self, i, j):
        R,T,z = self.R,self.T,self.z
        if not (type(i) is type(j) is int and 1 <= i <= R and 1 <= j <= T):
            raise IndexError((i,j))
        k = _first(0, z, lambda k: self.start(k+1) >= j)
        first, u, entering, levels, v = self.block(k)
        row = i-1-first
        if row < 0:
            return 0,0,0,0,0
        if row >= len(u):
            return 0,T,R,4,z
        # Each sparse column records its first row and the amount in that row.
        # If needed, the next row receives the rest.
        columns = []
        for e in (2,1,0):
            for w in range(e+1,3):
                for h,s in enumerate(levels):
                    if entering[h] == e and w < s:
                        columns.append((h,R))
        part = 0
        for h in range(len(u)-1):
            part += v[h]-u[h]
            columns.append((h,R-part))
        for w in (2,3):
            for h,s in enumerate(levels):
                if v[h] == z and s < w:
                    columns.append((h,R))
        P = entering[row]*R-u[row]
        pos = j-1-self.start(k)
        for j0,(h,top) in enumerate(columns):
            value = top if row == h else R-top if row == h+1 else 0
            if j0 == pos:
                Q = 0 if row <= h else top if row == h+1 else R
                H = P+Q+value
                ell = _ceil(H,R)
                return value,P,Q,ell,ell*R-H
            P += value
        raise ArithmeticError("missing block column")


class _BlockPacking(Packing):
    """Reuse the band geometry and tile ordering in reflected_crossings."""

    def __init__(self, plan):
        W,H,a,b,d,e,m0,n0,Z,R,T,g,flip,_ = plan
        self.W, self.H, self.a, self.b = W, H, a, b
        self.R, self.T, self.d, self.e = R, T, d, e
        self.M, self.C = a*m0, b*n0
        self.Z, self.scale, self.transpose = Z, g, flip
        self.table = (BalancedTable(3*R-T,d) if plan.method == "balanced" else
                      TranslatedTable(R,T,a*b-R*d*Z,d*Z))
        self.mcount = (W-d*T)//b*m0
        self.ccount = (W+d*R)//a*n0
        self.n = R*self.mcount + T*self.ccount

    def crossing(self, i, j):
        """Exact integer cuts even with rational offsets in the two-offset rule."""
        x,y,P,Q = super().crossing(i,j)
        if x.denominator != 1 or y.denominator != 1:
            raise ArithmeticError("nonintegral physical cut")
        return int(x),int(y),P,Q

    def _first_crossing(self, band, index, target):
        horizontal = band == "M"
        stop = self.T if horizontal else self.R

        def ends_after(pos):
            i,j = (index,pos) if horizontal else (pos,index)
            x,y,P,Q = self.crossing(i,j)
            end = x-self.d*P if horizontal else y+self.d*Q
            return end > target
        return _first(1, stop+1, ends_after)


class Certificate(NamedTuple):
    W: int
    H: int
    a: int
    b: int
    d: int
    e: int
    m0: int
    n0: int
    Z: int
    R: int
    T: int
    scale: int
    transpose: bool
    method: str

    def layout(self):
        """Use only after verifying the certificate against the five inputs."""
        if self.method in ("translated","balanced"):
            return _BlockPacking(self)
        if self.method == "reflected":
            return Packing(*self[:-1])
        raise ValueError("unrecognized method")

    def tile(self, index):
        if type(index) is not int:
            raise IndexError(index)
        return self.layout().tile(index)


def _inputs(A, B, a, b, n):
    return all(type(k) is int and k > 0 for k in (A,B,a,b,n))


def _plans(A, B, u, v, n):
    g = gcd(u, v)
    W0, H0, a0, b0 = A//g, B//g, u//g, v//g
    p = a0*b0
    K = W0*H0-n*p
    if K <= 0 or min(a0,b0) < 2 or min(W0,H0) < max(a0,b0):
        return
    for flip in (False,True):
        W,H = (H0,W0) if flip else (W0,H0)
        for a,b in ((a0,b0),(b0,a0)):
            r,s,x,y = (-W)%a, (-H)%a, W%b, H%b
            if min(r,s,x,y) == 0 or r+s > a or x+y > b:
                continue
            if r*s != K or x*y != K:
                continue
            d = gcd(r,x)
            R,T = r//d,x//d
            if not 2 <= R < T:
                continue
            e = s//T
            m0 = (H*pow(a,-1,b)%b)//R
            n0 = (H*pow(b,-1,a)%a)//T
            if (min(m0,n0,e) <= 0 or m0*a-n0*b != e or y != R*e or
                    s != T*e or R*m0*a+T*n0*b != H):
                continue
            Z = a*(-pow(a,-1,b)%b)
            q = _ceil(T,R)
            if r*(Z+1) >= p or W != (q+1)*p-(R+T)*d*Z-r:
                continue
            yield Certificate(W,H,a,b,d,e,m0,n0,Z,R,T,g,flip,"translated"), (r+s<a and x+y<b)


def decide(A, B, a, b, n, *, fractional=False):
    """Indexed plan for YES, False for an exclusion, None if unresolved."""
    if not _inputs(A,B,a,b,n) or type(fractional) is not bool:
        raise ValueError("five positive integers and optional Boolean required")
    for plan, strict in _plans(A,B,a,b,n):
        W,H,x,y,d,e,m0,n0,Z,R,T,g,flip,_ = plan
        q = _ceil(T,R)
        z = q*R-T
        num, den = x*y-R*d*Z, d*Z
        if max_cut_cost(R,z,num,den) < q:
            return plan
        if q == 3 and z >= 6 and R == 2*z-1 and num >= den*drop_budget(z,d):
            return plan._replace(method="balanced")
        if num >= den*z and R*R-T*z <= 1:
            return plan._replace(method="reflected")
        if fractional and not strict:
            continue
        if not enough_time(q,R,z,d,num,den):
            return False
        if increment_test(R,m0,n0,e,y):
            if num >= den*z:
                return False  # The reflected construction already tested Q <= 1.
            if q == 3:
                L = d*num//den
                B, C = d*(R-z), d*z
                delta = 2*L-B
                if delta > 0 and B < C < 3*L-4*delta:
                    return False
    return None


def verify(A, B, a, b, n, certificate):
    """Verify an affirmative record in polynomial bit time without expansion."""
    t = certificate
    if (not _inputs(A,B,a,b,n) or type(t) is not Certificate or len(t) != 14 or
            not all(type(x) is int for x in t[:12]) or
            type(t.transpose) is not bool or type(t.method) is not str):
        return False
    return t == decide(A,B,a,b,n)
