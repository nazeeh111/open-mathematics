"""Indexed construction for 'Short strips for pallet loading'.

All dimensions are reduced. Strip.from_board(W,H,a,b) takes the wall and tile
order of the theorem. Its tile(index) returns (x, y, width, height), zero based.
Outside the sufficient width range, ValueError does not decide feasibility.
No loop in this module expands a packet, a vacancy list or a run of strips.
"""
from dataclasses import dataclass
from math import gcd


def floors(n, d, u, c):
    """Sum floor((u*j+c)/d) for 0 <= j < n and nonnegative parameters."""
    total = 0
    while True:
        z, u = divmod(u, d)
        total += z*n*(n-1)//2
        z, c = divmod(c, d)
        total += z*n
        n, c = divmod(n*u+c, d)
        if not n:
            return total
        d, u = u, d


def permitted_rows(a, h, e, t):
    w = h+(e*t*h) % a
    if w >= a-1:
        return True
    u, c = (h, h) if e == 1 else (a-h, 0)
    return floors(t, a, u, c+a-1-w) == floors(t, a, u, c)


class MissingRow(ValueError):
    """A necessary residue is outside the available height at q=1."""


@dataclass(frozen=True)
class Grid:
    x: int
    y: int
    nx: int
    ny: int
    u: int
    v: int

    @property
    def count(self):
        return self.nx*self.ny

    def tile(self, index):
        if not 0 <= index < self.count:
            raise IndexError(index)
        j, i = divmod(index, self.nx)
        return self.x+i*self.u, self.y+j*self.v, self.u, self.v


@dataclass(frozen=True)
class Packet:
    strip: object
    x: int
    y: int
    n: int

    @property
    def count(self):
        return self.n**2*self.strip.l*self.strip.h

    def cell(self, row, col):
        board = self.strip
        x, y = self.x+col*board.l, self.y+row*board.h
        if row == col:
            return board._target(x, y, 1, 1)
        return board._free(x, y, board.l, board.h, int(col > row), int(row > col))

    def tile(self, index):
        if not 0 <= index < self.count:
            raise IndexError(index)
        cell, inside = divmod(index, self.strip.l*self.strip.h)
        return self.cell(*divmod(cell, self.n)).tile(inside)


class Strip:
    """The construction in the paper, for f=-1, q>=1."""

    @classmethod
    def from_board(cls, W, H, a, b):
        if min(a, b) < 3 or gcd(a, b) != 1 or min(W, H) <= 0:
            raise ValueError("Use positive walls and coprime tile sides at least three")
        u = pow(b, -1, a)
        s = 1 if 2*u < a else -1
        if W % a not in (1, a-1) or H % b != s % b:
            raise ValueError("Wall residues outside this ordering of the theorem")
        eta = 1 if W % a == 1 else -1
        t = W*H % (a*b)
        p = (W-b*((eta*u) % a))//(a*b)
        q = (H-a*((s*pow(a, -1, b)) % b))//(a*b)
        board = cls(a, b, t, s*eta, p, q)
        if (board.W, board.H) != (W, H):
            raise ValueError("Wall residues outside this ordering of the theorem")
        return board

    def __init__(self, a, b, t, e, p, q):
        if (min(a, b) < 3 or gcd(a, b) != 1 or not 0 < t < min(a, b)-1
                or e not in (-1, 1) or p < 0 or q < 1):
            raise ValueError("Input outside the short-strip hypotheses")
        self.a, self.b, self.t, self.e, self.p, self.q = a, b, t, e, p, q
        U = pow(b, -1, a)
        Z = (b*U-1)//a
        self.s = s = 1 if 2*U < a else -1
        self.h = h = min(U, a-U)
        self.l = l = min(Z, b-Z)
        self.L = L = a-h
        self.d = d = b-l
        self.m = m = t*h//a
        assert m == t*l//b and b*h-a*l == s
        self.z = z = (e*t*h) % a
        self.r = r = (-t*l) % b
        self.W = a*((l if e > 0 else d)+b*p+r)+s*e
        self.H = b*(L+a*q+z)+s
        self.count = (self.W*self.H-t)//(a*b)
        self.q0 = 1 if permitted_rows(a, h, e, t) else 2
        if self.q0 > q:
            raise MissingRow("A vacancy would lie too close to a horizontal wall")
        self.diagonal = e < 0 and m == 0 and t <= 2
        if self.diagonal:
            self.q0 = t-1
        self.w = h+(self.q0-1)*a+z
        self.Y = 2*L+self.w
        self.H0 = b*self.Y+s
        self.extra_bottom = self.extra_top = 0
        if self.diagonal:
            self.n, self.tokens, self.p0 = 0, t+1, t-1
        elif e > 0:
            self.n = m+2-self.q0
            self.tokens = 2*self.n-1
            if self.q0 == 2:
                self.extra_bottom = self.extra_top = 1
            elif m and self.packet_span(self.n)[2]*l > b:
                self.extra_bottom = 1
            self.p0 = 2*m+1+self.extra_bottom if self.q0 == 1 else 2*m
        else:
            self.n = m+self.q0-1
            self.tokens = 2*self.n+1
            self.p0 = 2*m-1 if self.q0 == 1 else 2*m+2
        assert self.p0 <= 2*m+2 and self.tokens > 0
        if self.p0 > p:
            raise ValueError("Width below this sufficient construction")
        self.X = (l if e > 0 else d)+b*self.p0+r
        self.W0 = a*self.X+s*e
        assert self.prefix(self.tokens)[0] == self.X
        self.base_count = self.prefix(self.tokens)[1]
        assert a*b*self.base_count+t == self.W0*self.H0
        self.extra = self._append()
        assert self.count == self.base_count+sum(grid.count for grid in self.extra)

    def alpha(self, i):
        if self.e > 0:
            return (-i*self.a) % self.h
        return max((i*self.a) % self.h, self.w-self.L-(self.n-i)*self.L)

    def packet_span(self, k):
        """Return lower and upper levels and number of cells in packet k, one based."""
        if self.e > 0:
            lo = self.alpha(k-1)
            hi = self.L+self.alpha(k) if k < self.n else self.w
        else:
            lo, hi = self.alpha(k), self.L+self.alpha(k-1)
        length, rem = divmod(hi-lo, self.h)
        assert rem == 0 and 0 <= lo <= hi <= self.w
        return lo, hi, length

    def prefix(self, j):
        """Width and tile count in the first j tokens."""
        if j == 0:
            return 0, 0
        if self.diagonal:
            return j*self.d, j*self.d*self.Y
        k = (j+int(self.e > 0))//2
        D = j-k
        if self.e > 0:
            level = self.packet_span(k)[1] if k > D else self.alpha(D)
        else:
            level = self.alpha(k)+(self.L if D > k else 0)
        total, rem = divmod(self.e*level+D*self.L, self.h)
        assert rem == 0 and total >= 0
        ends = int(k > 0)+int(k == self.n)
        bonus = (self.extra_bottom+self.extra_top)*int(k == self.n)
        width = (2*k+bonus)*self.b+self.e*ends*self.l-total*self.l+D*self.d
        return width, width*self.Y+self.s*(2*k+self.e*ends+bonus)

    def _free(self, x, y, w, h, i, k):
        return Grid(self.a*x+self.s*(i-(1-self.e)//2),
                    self.b*y+self.s*(1-k), w, h, self.a, self.b)

    def _target(self, x, y, i, k):
        return Grid(self.a*x+self.s*(self.e-i)//2,
                    self.b*y+self.s*(1+k)//2,
                    self.h if i > 0 else self.L,
                    self.l if k > 0 else self.d, self.b, self.a)

    def _append(self):
        a, b, P = self.a, self.b, self.a*self.b
        length = self.p-self.p0
        height = self.q-self.q0
        grids = []
        if length:
            grids.extend([Grid(self.W0, 0, length*a, self.d, b, a),
                          Grid(self.W0, a*self.d, length*b, self.q0*a+self.z, a, b)])
        if height:
            cols = (self.e*self.h) % a
            grids.extend([Grid(0, self.H0, cols, height*b, b, a),
                          Grid(b*cols, self.H0, self.p*b+self.r, height*a, a, b)])
        assert self.W0+length*P == self.W and self.H0+height*P == self.H
        return tuple(grids)

    def _dark(self, x, i):
        L, w, e, d = self.L, self.w, self.e, self.d
        plus = (1+e)//2
        if self.diagonal:
            yield self._free(x, 0, d, i*L, 0, 1)
            yield self._target(x, i*L, -1, -1)
            yield self._free(x, (i+1)*L, d, self.Y-(i+1)*L, 1, 0)
            return
        y = self.alpha(i)
        yield self._free(x, 0, d, L, int(e > 0 or i == 0), 1)
        yield self._free(x, L, d, y, plus, 1)
        yield self._target(x, L+y, -1, -1)
        yield self._free(x, 2*L+y, d, w-L-y, 1-plus, 0)
        yield self._free(x, L+w, d, L, int(e < 0 and i < self.n), 0)

    def _light(self, x, k):
        e, L, w, h, l = self.e, self.L, self.w, self.h, self.l
        lo, hi, size = self.packet_span(k)
        plus = (1+e)//2
        if e > 0:
            bottom = ('+-+' if k == 1 else '-+')+('-+' if k == self.n and self.extra_bottom else '')
            top = ('+-+' if k == self.n else '+-')+('-+' if k == self.n and self.extra_top else '')
        else:
            bottom = '-' if k == 1 else '+-'
            top = '-' if k == self.n else '-+'
        x1 = x
        for sign in bottom:
            yield self._target(x1, 0, 1 if sign == '+' else -1, -1)
            x1 += l if sign == '+' else self.d
        start = x1-size*l
        end = start
        for sign in top:
            yield self._target(end, L+w, 1 if sign == '+' else -1, -1)
            end += l if sign == '+' else self.d
        assert x < start <= x1 < end
        yield self._free(x1, 0, end-x1, L, plus, 1)
        yield self._free(x, L+w, start-x, L, 1-plus, 0)
        level_left, level_right = (lo, hi) if e > 0 else (hi, lo)
        yield self._free(x, L, start-x, level_left, plus, 0)
        yield self._free(x, L+level_left, start-x, w-level_left, 1-plus, 0)
        yield self._free(x1, L, end-x1, level_right, plus, 1)
        yield self._free(x1, L+level_right, end-x1, w-level_right, 1-plus, 1)
        yield self._free(start, L, size*l, lo, plus, 0)
        yield self._free(start, L+hi, size*l, w-hi, 1-plus, 1)
        if size:
            yield Packet(self, start, L+lo, size)

    def parts(self, j):
        """Constant-size list for token j, zero based."""
        if not 0 <= j < self.tokens:
            raise IndexError(j)
        x, count = self.prefix(j)
        if self.diagonal:
            seq = self._dark(x, j)
        elif j % 2 == int(self.e < 0):
            seq = self._light(x, j//2+1)
        else:
            seq = self._dark(x, (j+1)//2)
        parts = tuple(z for z in seq if z.count)
        assert self.prefix(j+1)[1] == count+sum(z.count for z in parts)
        return parts

    def tile(self, index):
        if not 0 <= index < self.count:
            raise IndexError(index)
        if index < self.base_count:
            lo, hi = 0, self.tokens
            while hi-lo > 1:
                mid = (lo+hi)//2
                if self.prefix(mid)[1] <= index:
                    lo = mid
                else:
                    hi = mid
            index -= self.prefix(lo)[1]
            seq = self.parts(lo)
        else:
            index -= self.base_count
            seq = self.extra
        for z in seq:
            if index < z.count:
                return z.tile(index)
            index -= z.count
        raise AssertionError("Tile count and rank disagree")
