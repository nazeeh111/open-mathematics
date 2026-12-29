"""Arithmetic bounds and indexed packings for two shifted pallet walls.

bounds(A, B, u, v) gives (upper, plan), or (None, None) outside both rules.
For a recognized input, n > upper certifies NO.  For n <= plan.count use
verify(A, B, u, v, n, plan) for YES.  A count in between remains undecided.
excluded(A, B, u, v, n) is a separate rank obstruction, also usable outside
the two families.  Its False result is inconclusive.

All arguments except the plan are positive integers in original units.
plan.grid_at(i) and plan.tile_at(i) use zero-based indices below plan.groups
and plan.count respectively.  Both return Grid in the input axis order.
Coordinates and sizes are normalized.  Multiply x, y, w and h by gcd(u, v)
for the original board.  Indexing and verification never expand a packing.
"""
from dataclasses import dataclass
from math import gcd


def _normalize(A, B, u, v, n):
    if not all(type(x) is int and x > 0 for x in (A, B, u, v, n)):
        raise ValueError("five positive integers required")
    g = gcd(u, v)
    return A//g, B//g, min(u, v)//g, max(u, v)//g


def excluded(A, B, u, v, n):
    """True certifies NO by the horizontal interval count. False is inconclusive."""
    w, h, a, b = _normalize(A, B, u, v, n)
    if a < 2 or b % a != 1:
        return False
    d = b//a
    for W, H in ((w, h), (h, w)):
        Q, x = divmod(W, b)
        R, y = divmod(H, b)
        p = a-x
        ell = Q-p
        if (min(x, y, ell, R) > 0 and p >= 2*y and p-ell > y
                and W*H-n*a*b == y*(b+x)
                and n > (d*p+1)*R + ell*(d*R + R//(a-y))):
            return True
    return False


@dataclass(frozen=True)
class Grid:
    x: int
    y: int
    w: int
    h: int
    columns: int
    rows: int

    @property
    def count(self):
        return self.columns*self.rows

    def swap(self):
        return Grid(self.y, self.x, self.h, self.w, self.rows, self.columns)

    def move(self, x, y):
        return Grid(x+self.x, y+self.y, self.w, self.h, self.columns, self.rows)

    def tile(self, index):
        _index(index, self.count)
        row, col = divmod(index, self.columns)
        return Grid(self.x+col*self.w, self.y+row*self.h, self.w, self.h, 1, 1)


def _index(i, count):
    if type(i) is not int or not 0 <= i < count:
        raise IndexError(i)


def _block(a, d, s, n, i, j, mark, horizontal):
    """Block (i, j) in the balanced array of slope s/n with a 1-based mark."""
    def F(k):
        return k*s//n

    b = d*a+1
    v = i-F(i+j)+F(j)   # vertical blocks to the left
    u = F(i+j)-F(i)     # horizontal blocks below
    x = i*b-v-(d-1)*a*int(not horizontal and v >= mark)
    y = j*b-u-(d-1)*a*int(horizontal and u >= mark)
    if F(i+j+1) > F(i+j):
        return Grid(x, y, b, a, 1, 1 if horizontal and u+1 == mark else d)
    return Grid(x, y, a, b, 1 if not horizontal and v+1 == mark else d, 1)


@dataclass(frozen=True)
class _Array:
    """The balanced array and its cap, before an optional axis swap."""
    a: int
    d: int
    P: int
    q: int
    s: int
    t: int
    g: int
    flip: bool

    @property
    def b(self):
        return self.d*self.a+1

    @property
    def A(self):
        return self.P+self.s

    @property
    def groups(self):
        return (self.A+1)*(self.t+self.g)+1

    @property
    def count(self):
        return self.d*self.A*(self.q+self.t)+self.A+self.t+self.g

    def _block(self, i, j):
        return _block(self.a, self.d, self.s, self.A+1, i, j, self.P+1, False)

    def read(self, index, tile):
        width = self.d*self.A+1 if tile else self.A+1
        j, r = divmod(index, width)
        if j >= self.t+self.g:
            cap = Grid(0, self.t*self.b+self.g*(self.b-1), self.b, self.a,
                       self.A, self.d*(self.q-self.g)+1)
            grid = cap.tile(index-width*(self.t+self.g)) if tile else cap
        elif tile:
            v0 = j-j*self.s//(self.A+1)
            last = (v0+self.P)*(self.A+1)//(self.P+1)-j
            i, offset = divmod(r+(self.d-1)*int(r > self.d*last), self.d)
            grid = self._block(i, j).tile(offset)
        else:
            grid = self._block(r, j)
        return grid.swap() if self.flip else grid


def _pick(grids, index, tile):
    """Read a constant-length list of grids, omitting empty rectangles."""
    for g in grids:
        if not g.count:
            continue
        size = g.count if tile else 1
        if index < size:
            return g.tile(index) if tile else g
        index -= size
    raise ArithmeticError("grid index out of range")


@dataclass(frozen=True)
class _Frame:
    """K-1 staggered regions followed by a frame on the transposed pallet."""
    a: int
    d: int
    P: int
    q: int
    s: int
    t: int
    m: int
    steps: int

    @property
    def _step_count(self):
        return self.P*(self.d*(self.q+self.t)+1)+self.t

    @property
    def count(self):
        C = self.P+self.s
        return self.steps*self._step_count+C*(self.d*(self.q+self.t)+1)+self.t+self.m

    @property
    def groups(self):
        # The first shifted strip has height zero.  Omit it in all cases.
        return 3*self.steps+4+self.P*(self.t+1)

    def _array(self, index, tile):
        P, s, t, m, d = self.P, self.s, self.t, self.m, self.d
        i, r = divmod(index, d*t+1 if tile else t+1)
        if tile:
            # First n with floor(n*s/P) = floor(i*s/P)+m+1.
            n = ((i*s//P+m+1)*P+s-1)//s
            marked = n-i-1
            j, offset = divmod(r+(d-1)*int(r > d*marked), d)
        else:
            j = r
        g = _block(self.a, d, s, P, i, j, m+1, True)
        return g.tile(offset) if tile else g

    def read(self, index, tile):
        a, d, P, q, s, t, m = self.a, self.d, self.P, self.q, self.s, self.t, self.m
        b, y = d*a+1, a-P
        leading = self.steps*self._step_count if tile else max(0, 3*self.steps-1)
        if index < leading:
            if tile:
                i, r = divmod(index, self._step_count)
            else:
                # Region 0 has two grids.  Every later region has three.
                i = (index+1)//3
                r = index-max(0, 3*i-1)
            X, beta = i*P*b, i*(d*t+1)
            return _pick((Grid(X+y, 0, b, a, P, beta),
                          Grid(X, beta*a, a, b, d*P+1, t),
                          Grid(X, beta*a+t*b, b, a, P, d*q+1-beta)), r, tile).swap()

        index -= leading
        X, beta = self.steps*P*b, self.steps*(d*t+1)
        C, L, U = P+s, (d*s+1)*a, t*b+(d*m+1)*a
        blocks = P*(d*t+1 if tile else t+1)
        if index < blocks:
            return self._array(index, tile).move(X+L, beta*a).swap()
        return _pick((Grid(X+y, 0, b, a, C, beta),
                      Grid(X, beta*a, a, b, d*s+1, t),
                      Grid(X, beta*a+t*b, b, a, s, d*m+1),
                      Grid(X+s*b, beta*a+U-m*b, a, b, d*P+1, m),
                      Grid(X, beta*a+U, b, a, C, d*(q-m)-beta)),
                     index-blocks, tile).swap()


@dataclass(frozen=True)
class Plan:
    """Second family.  attained means reaching the area bound."""
    h: int
    ell: int
    x: int
    y: int
    d: int
    K: int
    transpose: bool = False

    @property
    def a(self):
        return self.h*self.ell+self.x+1

    @property
    def b(self):
        return self.d*self.a+1

    @property
    def M(self):
        return self.d*(self.h*self.ell+1)+1

    @property
    def R(self):
        return (self.K+1)*self.a-(self.h+1)*self.y

    @property
    def W(self):
        return self.M*self.a+self.ell*self.b

    @property
    def H(self):
        return self.R*self.b+self.y

    @property
    def area_bound(self):
        return self.M*self.R+self.ell*(self.d*self.R+self.K+1)

    @property
    def attained(self):
        return self.K >= self.h and self.d >= self.h-1

    @property
    def _reduction(self):
        # At K >= h the base board only needs K=h.  The other periods tile.
        k = min(self.K, self.h)
        z = min(self.x, self.y)
        P = self.a-z
        loss = (self.h-k)*self.ell*z+z-self.y
        j = (loss+P-1)//P
        return k, z, P, j, j*P-loss

    @property
    def upper(self):
        if self.K >= self.h:
            return self.area_bound-int(not self.attained)
        k, z, P, j, e = self._reduction
        u = self.h*self.y-k*z
        bar = e*(self.d*P+1) < (P-self.ell)*u
        mixed = k*e < min(u, self.ell+z-self.y-j)
        return self.area_bound-j-int(bar or mixed)

    @property
    def _base(self):
        k, z, P, j, e = self._reduction
        m = k*self.ell+z-self.y-j
        r = (self.h-k)*self.y
        if k < self.h and e < m and j*(self.a-self.y) >= (self.ell+1)*r:
            return _Frame(self.a, self.d, self.a-self.y, self.a-self.x,
                          self.a-self.y-r, self.ell, self.ell-j, k-1)
        s, t = self.ell, k*self.a-self.h*self.y
        if self.x > self.y:
            s, t = t, s
        q = self.a-max(self.x, self.y)
        g = m-int(e < m)
        return _Array(self.a, self.d, P, q, s, t, g, self.x > self.y)

    @property
    def _strips(self):
        periods = max(0, self.K-self.h)
        if not periods:
            return ()
        a, b = self.a, self.b
        Y = self.H-periods*a*b
        return (Grid(0, Y, a, b, self.M, periods*a),
                Grid(self.M*a, Y, b, a, self.ell, periods*b))

    @property
    def count(self):
        if self.attained:
            return self.area_bound
        return self._base.count+max(0, self.K-self.h)*self.W

    @property
    def groups(self):
        core = 3*self.h+1 if self.attained else self._base.groups
        return core+len(self._strips)

    def _steps(self, index, tile):
        a, b, h, ell = self.a, self.b, self.h, self.ell
        q = a-self.y
        step = self.d*ell+1
        height = self.d*q+1
        unit = ell*height if tile else 1
        if index < (h+1)*unit:
            i, offset = divmod(index, unit)
            left = i*step if i < h else self.M
            grid = Grid(left*a, i*q*b, b, a, ell, height)
        else:
            index -= (h+1)*unit
            if tile:
                rise = (h+1)*q
                i = min(h, 1+index//(step*rise))
                offset = index-(i-1)*step*rise
            else:
                i, top = divmod(index, 2)
                i += 1
            left = (i-1)*step
            width = step if i < h else self.M-left
            if tile:
                top = offset >= width*i*q
                if top:
                    offset -= width*i*q
            if top:
                grid = Grid(left*a, i*q*b+self.y, a, b, width, (h+1-i)*q)
            else:
                grid = Grid(left*a+ell*b, 0, a, b, width, i*q)
        return grid.tile(offset) if tile else grid

    def _read(self, index, tile):
        total = self.count if tile else self.groups
        _index(index, total)
        def size(grid):
            return grid.count if tile else 1
        strips = self._strips
        core = total-sum(size(g) for g in strips)
        if index < core:
            grid = self._steps(index, tile) if self.attained else self._base.read(index, tile)
        else:
            index -= core
            for strip in strips:
                if index < size(strip):
                    grid = strip.tile(index) if tile else strip
                    break
                index -= size(strip)
            else:
                raise ArithmeticError("strip index out of range")
        return grid.swap() if self.transpose else grid

    def grid_at(self, index):
        return self._read(index, False)

    def tile_at(self, index):
        return self._read(index, True)


@dataclass(frozen=True)
class OneUnit:
    """Theorem 1.1. The a-1 step layout is used only at and above both thresholds."""
    a: int
    d: int
    K: int
    transpose: bool = False

    @property
    def b(self):
        return self.d*self.a+1

    @property
    def M(self):
        return self.d*(self.a-1)+1

    @property
    def W(self):
        return (self.a+1)*self.b+1

    @property
    def H(self):
        return self.K*self.a*self.b+1

    @property
    def area_bound(self):
        return self.K*self.W+1

    @property
    def attained(self):
        return self.K >= self.a-1 and self.d >= self.a-2

    @property
    def count(self):
        return self.K*self.W+int(self.attained)

    @property
    def _extended(self):
        return self.K-((self.a-1) if self.attained else 0)

    @property
    def groups(self):
        # Vertical tiles are singleton grids in band order.
        core = self.a*(self.a-1)*self.M+3+self.a if self.attained else 0
        return core+2*int(self._extended > 0)

    def _band(self, r, i):
        # Horizontal letters have width b. Each vertical run is given as
        # (start delay, length). Ignore horizontal letters in the V index.
        a, d, b, M = self.a, self.d, self.b, self.M
        m = a-1
        if r < m:
            word = (None, (0, 1), None, (0, M-1))
        elif r == m:
            word = (None, (0, 1), (1, d+1), None, (0, M-d-2))
        elif r == a:
            word = ((0, d+1), None, (1, 1), None, (0, M-d-2))
        elif r < 2*m:
            word = (None, (0, d+1), (1, 1), None, (0, M-d-2))
        elif r < 3*m:
            word = (None, None, (1, d+2), (0, M-d-2))
        else:
            t = (r//m-1)*(d+1)+1
            word = (None, (1, t), None, (0, M-t))
        x = 0
        for entry in word:
            if entry is None:
                x += b
            else:
                delay, length = entry
                if i < length:
                    return Grid(x+i*a, r*b+delay, a, b, 1, 1)
                i -= length
                x += length*a
        raise ArithmeticError("unassigned vertical tile")

    def _read(self, index, tile):
        _index(index, self.count if tile else self.groups)
        a, b, d = self.a, self.b, self.d
        U = (a-1)*b
        Z = a*b
        core_height = 0
        if self.attained:
            core_height = a*U+1
            n = a*(a-1)*self.M
            if index < n:
                return self._band(*divmod(index, self.M))
            index -= n
            for g in (Grid(0, 0, b, a, 1, b),
                      Grid((d+1)*a, Z+1, b, a, 1, d),
                      Grid(0, Z+b, b, a, 1, (core_height-Z-b)//a)):
                unit = g.count if tile else 1
                if index < unit:
                    return g.tile(index) if tile else g
                index -= unit
            unit = (U+1)//a if tile else 1
            if index < a*unit:
                i, offset = divmod(index, unit)
                x = (b+a, b+(d+2)*a, b)[i] if i < 3 else b+((i-1)*(d+1)+1)*a
                g = Grid(x, i*U, b, a, 1, (U+1)//a)
                return g.tile(offset) if tile else g
            index -= a*unit
        periods = self._extended
        for g in (Grid(0, core_height, a, b, self.M, periods*a),
                  Grid(self.M*a, core_height, b, a, 2, periods*b)):
            unit = g.count if tile else 1
            if index < unit:
                return g.tile(index) if tile else g
            index -= unit
        raise ArithmeticError("strip index out of range")

    def grid_at(self, index):
        grid = self._read(index, False)
        return grid.swap() if self.transpose else grid

    def tile_at(self, index):
        grid = self._read(index, True)
        return grid.swap() if self.transpose else grid


def bounds(A, B, u, v):
    """Return an upper count and indexed packing, or (None, None) off domain."""
    w, h0, a, b = _normalize(A, B, u, v, 1)
    if a < 2 or b % a != 1:
        return None, None
    best, upper = None, None
    for W, H, swap in ((w, h0, False), (h0, w, True)):
        Q, x = divmod(W, b)
        R, y = divmod(H, b)
        if a >= 5 and Q == a+1 and x == y == 1 and R >= a and R % a == 0:
            c = OneUnit(a, b//a, R//a, swap)
            return c.count, c
        p = a-x
        ell = Q-p
        if min(x, y, ell) <= 0 or p <= 1:
            continue
        h, r = divmod(p-1, ell)
        if r or h < 2 or ell < h*y:
            continue
        k, r = divmod(R+(h+1)*y, a)
        if r or k < 2:
            continue
        c = Plan(h, ell, x, y, b//a, k-1, swap)
        cap = c.upper
        upper = cap if upper is None else min(upper, cap)
        if best is None or c.count > best.count:
            best = c
    return upper, best


def verify(A, B, u, v, n, record):
    """Check the canonical arithmetic witness. No calls to the grid or tile reader."""
    _normalize(A, B, u, v, n)
    if type(record) not in (Plan, OneUnit):
        return False
    fields = vars(record)
    if fields.keys() != type(record).__annotations__.keys():
        return False
    if any(type(fields[k]) is not t for k, t in type(record).__annotations__.items()):
        return False
    _, expected = bounds(A, B, u, v)
    return record == expected and n <= record.count
