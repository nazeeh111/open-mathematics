"""Pallets whose two capacity corrections change from zero to one.

See one-change.tex. Generate and verify from the five original integers.
Grid and tile indices are zero-based. Coordinates are in gcd-normalized
units, in the original order of the pallet axes.
"""
from dataclasses import dataclass, replace
from math import isqrt

from cyclic import Grid, normalized
from thin import floor_sum


def _index(i, size):
    if type(i) is not int or not 0 <= i < size:
        raise IndexError(i)


def _cell(g, i):
    row, col = divmod(i, g.columns)
    return Grid(g.x+col*g.w, g.y+row*g.h, g.w, g.h, 1, 1)


@dataclass(frozen=True)
class _Patch:
    x: int
    y: int
    columns: int
    rows: int
    num: int
    den: int
    a: int
    b: int
    vertical: int = 0
    horizontal: int = 0

    @property
    def count(self):
        d = self.b//self.a
        singles = self.columns if self.horizontal else self.rows if self.vertical else 0
        return self.columns*self.rows*d-(d-1)*singles

    def block(self, i, j):
        """A block of d tiles, or a singleton at a distinguished step."""
        def f(k):
            return k*self.num//self.den

        a, b = self.a, self.b
        d, c = divmod(b, a)
        h = f(i+j)
        v0 = i-h+f(j)
        h0 = h-f(i)
        x = self.x+i*b-v0*c-(d-1)*a*int(0 < self.vertical <= v0)
        y = self.y+j*b-h0*c-(d-1)*a*int(0 < self.horizontal <= h0)
        if f(i+j+1) == h:
            return Grid(x, y, a, b, 1 if v0+1 == self.vertical else d, 1)
        return Grid(x, y, b, a, 1, 1 if h0+1 == self.horizontal else d)

    def grid_at(self, index):
        if self.horizontal:
            i, j = divmod(index, self.rows)
        else:
            j, i = divmod(index, self.columns)
        return self.block(i, j)

    def tile_at(self, index):
        """Invert a prefix count in the row or column with one singleton."""
        d, n, z = self.b//self.a, self.num, self.den
        if self.horizontal:
            i, k = divmod(index, (self.rows-1)*d+1)
            singled = ((i*n//z+self.horizontal)*z-1)//n-i
            j, k = divmod(k+(d-1)*int(k > d*singled), d)
        elif self.vertical:
            j, k = divmod(index, (self.columns-1)*d+1)
            # The vertical prefix at position j is ceil(j*(z-n)/z).
            prev = -(-j*(z-n)//z)
            singled = (prev+self.vertical-1)*z//(z-n)-j
            i, k = divmod(k+(d-1)*int(k > d*singled), d)
        else:
            cell, k = divmod(index, d)
            j, i = divmod(cell, self.columns)
        return _cell(self.block(i, j), k)


@dataclass(frozen=True)
class _Steps:
    """Ordinary steps and the free levels between them, in the last region."""
    x: int
    start: int
    a: int
    b: int
    p: int
    t: int
    j: int
    z: int

    @property
    def d(self):
        return self.b//self.a

    @property
    def width(self):
        return self.j*self.p+self.z

    @property
    def levels(self):
        return self.d*self.j*(self.t+1)+2*(self.j-1)

    def _index(self, l):
        if l == 0:
            return 0
        if l == self.j:
            return self.t-1
        return (l*(self.d*self.p+1)-1)//(self.d*self.z)

    def _sum(self, n):
        """Sum i_l for l < n, including the special endpoints if present."""
        D = self.d*self.p+1
        return (floor_sum(max(0, min(n, self.j)-1), self.d*self.z, D, D-1)
                + (self.t-1 if n > self.j else 0))

    def size(self, tile):
        w = self.width
        cost = self.d*w+1 if tile else w-self.p+self.d*self.p+1
        return self.j*(self.t+1)*cost+2*(self.j-1)*w

    def read(self, index, tile):
        """Select by a prefix sum, then locate the position inside one step."""
        a, b, p, t, j, z = self.a, self.b, self.p, self.t, self.j, self.z
        d, c = divmod(b, a)
        D, width = d*p+1, self.width
        copies = d if tile else 1
        cost = (width-p)*copies+D
        level = self.start

        def H(x, phase, n, k):
            return Grid(x, (level+k)*a+phase*c, b, a, 1, 1 if tile else n)

        def V(x, phase):
            return Grid(x, level*a+phase*c, a, b, 1, 1)

        for part in ("initial", "middle", "final"):
            if part == "middle":
                if index >= (t-1)*cost:
                    index -= (t-1)*cost
                    level += (t-1)*d
                    continue
                i, k = divmod(index, cost)
                level += d*i
                left, early = divmod((i+1)*d*z, D)
                x = self.x
                if k < left*p*copies:
                    col, row = divmod(k, copies)
                    return H(x+col*b, self._index(col//p+1), d, row)
                x += left*p*b
                k -= left*p*copies
                if k < early:
                    return V(x+k*a, i)
                x += early*a
                k -= early
                if k < z*copies:
                    col, row = divmod(k, copies)
                    return H(x+col*b, i+1, d, row)
                x += z*b
                k -= z*copies
                if k < D-early:
                    return V(x+k*a, i+1)
                col, row = divmod(k-(D-early), copies)
                phase = self._index(left+1+col//p)+1
                return H(x+(D-early)*a+col*b, phase, d, row)

            initial = part == "initial"

            def steps(n):
                if initial:
                    return n+self._sum(j)-self._sum(j-n)
                return n*t-self._sum(j+1)+self._sum(j-n+1)

            def prefix(n):
                return cost*steps(n)+min(n, j-1)*width

            if index >= prefix(j):
                index -= prefix(j)
                level += steps(j)*d+j-1
                continue
            # In the order of increasing run lengths, prefix(n)/cost
            # lies between D*n*(n-1)/(2*d*z) and that quantity plus 3*n.
            # This bounds the inverse by at most five possible indices.
            target = prefix(j)-1-index if initial else index
            root = isqrt((2*target*d*z)//(D*cost))
            if initial:
                low, high = max(0, j-root-2), min(j, j-root+3)
            else:
                low, high = max(0, root-3), min(j, root+2)
            while high-low > 1:
                mid = (high+low)//2
                if prefix(mid) <= index:
                    low = mid
                else:
                    high = mid
            l = j-low-1
            step, k = divmod(index-prefix(low), cost)
            level += d*(steps(low)+step)+low
            pos = l*p+(z if initial else 0)
            duration = self._index(l)+1 if initial else t-self._index(l+1)
            free = step == duration
            if not free and pos*copies <= k < pos*copies+D:
                phase = step if initial else self._index(l+1)+step
                return V(self.x+pos*b+(k-pos*copies)*a, phase)
            right = k >= (pos if free else pos*copies+D)
            if free:
                col, row = k, 0
            else:
                col, row = divmod(k-D*int(right), copies)
                col += p*int(right)
            if initial:
                phase = self._index((col-z)//p)+1 if right else 0
            else:
                phase = t if right else self._index(col//p+1)
            return H(self.x+col*b+(a-p*c)*int(right), phase, 1 if free else d, row)
        raise ArithmeticError("inconsistent step count")


@dataclass(frozen=True)
class _LastPhase:
    """One shortened column at a time on the left, full runs on the right."""
    a: int
    b: int
    p: int
    t: int

    def size(self, tile):
        p, t, d = self.p, self.t, self.b//self.a
        q = p-1
        P = q//t
        if tile:
            return (q+t)*(d*p+1+P*(d*q+1))
        return 3*p+3*P-1

    def read(self, index, tile):
        a, b, p, t = self.a, self.b, self.p, self.t
        d, c = divmod(b, a)
        q = p-1
        P = q//t
        D, E = d*p+1, d*q+1
        shift = a-p*c
        u = d*t+2-P
        step = d*t+1

        def pick(i, *grids):
            for g in grids:
                size = g.columns*g.rows if tile else 1
                if i < size:
                    return _cell(g, i) if tile else g
                i -= size
            raise ArithmeticError("inconsistent last-phase count")

        n = D*(t-1) if tile else 1
        if index < n:
            return pick(index, Grid(0, 0, a, b, D, t-1))
        index -= n
        n = p*D if tile else 3*p-1
        if index < n:
            i, k = divmod(index, D if tile else 3)
            x = (p-1-i)*b
            y = (t-1)*b+(1+d*i)*a
            return pick(k, Grid(x, (t-1)*b, b, a, 1, 1+d*i),
                        Grid(x, y, a, b, d, 1),
                        Grid(x-c, y+b, b, a, 1, d*(p-1-i)))
        index -= n
        n = P*q*u if tile else 1
        if index < n:
            return pick(index, Grid(D*a, 0, b, a, P*q, u))
        index -= n
        if tile:
            i, k = divmod(index, E*t+(P-1)*step*q)
        else:
            # The first bottom and last top grids are absent.
            i, k = divmod(index+1, 3)
        x = p*b-c+(P-1-i)*q*b
        y = (u+i*step)*a
        return pick(k, Grid(x, u*a, b, a, q, i*step),
                    Grid(x, y, a, b, E, t),
                    Grid(x+shift+c, y+t*b, b, a, q, (P-1-i)*step))


@dataclass(frozen=True)
class Plan:
    a: int
    b: int
    p: int
    q: int
    s: int
    t: int
    stacks: int
    frame: bool
    transpose: bool
    split: bool = False
    cut: int = 0
    last_phase: bool = False

    def _stack(self, i):
        """Three grids, with the lower grid absent at index zero."""
        p, q, t, a, b = self.p, self.q, self.t, self.a, self.b
        d = b//a
        x = i*p*b
        u = i*(d*t+1)
        out = []
        if u:
            out.append(Grid(x+(d*p+1)*a-p*b, 0, b, a, p, u))
        out.append(Grid(x, u*a, a, b, d*p+1, t))
        out.append(Grid(x, u*a+t*b, b, a, p, d*q+1-u))
        return out

    def _last(self):
        """The last region always has at most one indexed array."""
        p, q, t, a, b = self.p, self.q, self.t, self.a, self.b
        if self.last_phase:
            return [_LastPhase(a, b, p, t)]
        s = self.s-self.stacks*p
        Q, B = p+s, q+t
        d, c = divmod(b, a)
        x, u = self.stacks*p*b, self.stacks*(d*t+1)
        y = u*a
        if d == 1 and s*t >= (p+1)*(q+1):
            return [_Patch(x, y, Q+1, B+1, s, Q+1, a, b)]
        out = []
        if u:
            out.append(Grid(x+a-p*c, 0, b, a, Q, u))
        if self.split:
            j, z = divmod(Q, p)
            steps = _Steps(x, u, a, b, p, t, j, z)
            out.append(steps)
            high = (u+steps.levels)*a+t*c
            top = d*B+1-u-steps.levels
        elif self.frame:
            m = s*t//p
            right = x+max(s*b, (d*s+1)*a)
            high = y+t*b+max(m*b, (d*m+1)*a)
            out.extend((
                Grid(x, y, a, b, d*s+1, t),
                Grid(x, y+t*b, b, a, s, d*m+1),
                Grid(x+s*b, high-m*b, a, b, d*p+1, m),
                _Patch(right, y, p, t+1, s, p, a, b, horizontal=m+1)))
            top = d*(q-m)-u
        else:
            g = min(q, s*t//(p+1))
            if t+g:
                out.append(_Patch(x, y, Q+1, t+g, s, Q+1, a, b, vertical=p+1))
            high = y+t*b+d*g*a
            top = d*(q-g)+1-u
        if top:
            out.append(Grid(x, high, b, a, Q, top))
        if self.cut:
            out.append(Grid(x+Q*b+a-p*c, 0, a, b, d*self.cut, B))
        return out

    @property
    def count(self):
        d = self.b//self.a
        stacks = self.stacks*(self.p*(d*(self.q+self.t)+1)+self.t)
        return stacks+sum(g.size(True) if isinstance(g, (_Steps, _LastPhase)) else
                          g.count if isinstance(g, _Patch) else g.columns*g.rows
                          for g in self._last())

    @property
    def groups(self):
        return max(0, 3*self.stacks-1)+sum(
            g.size(False) if isinstance(g, (_Steps, _LastPhase)) else
            g.columns*g.rows if isinstance(g, _Patch) else 1 for g in self._last())

    def _read(self, index, tile):
        if tile:
            step = self.p*((self.b//self.a)*(self.q+self.t)+1)+self.t
            stacks = self.stacks*step
            if index < stacks:
                i, index = divmod(index, step)
                parts = self._stack(i)
            else:
                index -= stacks
                parts = self._last()
        else:
            stacks = max(0, 3*self.stacks-1)
            if index < stacks:
                i, k = divmod(index+1, 3)
                return self._stack(i)[k-int(i == 0)]
            index -= stacks
            parts = self._last()
        for g in parts:
            if isinstance(g, (_Steps, _LastPhase)):
                size = g.size(tile)
                if index < size:
                    return g.read(index, tile)
            elif isinstance(g, _Patch):
                size = g.count if tile else g.columns*g.rows
                if index < size:
                    return g.tile_at(index) if tile else g.grid_at(index)
            else:
                size = g.columns*g.rows if tile else 1
                if index < size:
                    return _cell(g, index) if tile else g
            index -= size
        raise ArithmeticError("inconsistent certificate")

    def _orient(self, g):
        if not self.transpose:
            return g
        return Grid(g.y, g.x, g.h, g.w, g.rows, g.columns)

    def grid_at(self, index):
        """Read a rectangular grid of tiles, without visiting other grids."""
        _index(index, self.groups)
        return self._orient(self._read(index, False))

    def tile_at(self, index):
        """Read a singleton grid, with no enumeration of its predecessors."""
        _index(index, self.count)
        return self._orient(self._read(index, True))


def _profile(W, a, b):
    Q, x = divmod(W, b)
    c = b%a
    if not c or x >= a or not a <= x+Q*c < 2*a:
        return None
    p = (a-x+c-1)//c
    return p, Q-p


def _build(a, b, p, q, s, t, m, flip):
    """Try for a gain of t+m using this choice of axes."""
    e = s*t-p*m
    d = b//a
    if e >= m:
        return Plan(a, b, p, q, s, t, 0, False, flip)
    if e < 0 or m-e > (d*(q-m)+1)*t:
        return None
    k, z = divmod(s, p)
    if m-e <= k*t:
        return Plan(a, b, p, q, s, t, (m-e+t-1)//t, False, flip)
    if e >= p-z:
        return Plan(a, b, p, q, s, t, k, True, flip)
    return None


def _possible(p, q, s, t, d, m, e):
    """Apply the interval and short-side tests without enumerating r."""
    if t >= q:
        p, q, s, t, m = q, p, t, s, p-q+m
        e = s*t-p*m
    # The new t is < q. The allowed number of low columns can be zero
    # only when the overlap and divisibility tests allow that endpoint.
    low = int(e < p-s or (e == 0 and s % p != 0))
    other = e-(p-q)*(q-m)
    high = q-m-int(other < q-t or (other == 0 and t % q != 0))
    # Affine lower bounds for d*mu, d*delta, written as (offset, slope).
    A = [(0, 0), (d*(m-(d*(q-m)+1)*t), d*(d*t+1))]
    B = [(0, 0), (d*(p-s), -d*(d*s+1))]
    k, z = divmod(s, p)
    for left, right in ((A+[(m-k*t, 1)], B), (A, B+[(p-z, -1)])):
        lo, hi = low, high
        for a0, a1 in left:
            for b0, b1 in right:
                slope, room = d*(p-q)+a1+b1, d*e-a0-b0
                if slope > 0:
                    hi = min(hi, room//slope)
                elif slope < 0:
                    lo = max(lo, -(room//(-slope)))
                elif room < 0:
                    hi = -1
        if lo <= hi and min(lo*(p-m-lo), hi*(p-m-hi)) <= e:
            return True
    return False


def _outside(intervals, B, C):
    """Intersect the list of integer intervals with r*r - B*r + C >= 0."""
    disc = B*B-4*C
    if disc <= 0:
        return intervals
    # The rejected points have (2r-B)^2 <= disc-1.
    h = isqrt(disc-1)
    left, right = (B-h-1)//2, (B+h)//2+1
    out = []
    for l, u in intervals:
        if l <= left:
            out.append((l, min(u, left)))
        if right <= u:
            out.append((max(l, right), u))
    return out


def _candidates(p, q, s, t, d, m):
    """At most a constant number of possible strip widths, in either order."""
    e = s*t-p*m
    spans = _outside([(0, q-m)], p-m, e)
    spans = _outside(spans, p-m+1+d*t, e-m+(d*(q-m)+1)*t)
    for lo, hi in spans:
        # If m+r can be a multiple of t, the staggered test succeeds.
        aligned = lo+(-(m+lo))%t
        if aligned <= hi:
            yield aligned
            continue
        yield lo
        if hi != lo:
            yield hi
        # On this interval K=floor(s/(p-r)) is constant.
        K = (m+lo)//t
        j0 = m-K*t
        # In the split test t <= p-r, K+1 >= j0+r and
        # d*(q-m-r)+1 >= K+j0+r-1. The remaining test is convex.
        end = min(hi, p-t, K+1-j0, (d*(q-m)+2-K-j0)//(d+1))
        if lo < end < hi:
            yield end


def _with_strip(a, b, p, q, s, t, m, flip):
    d = b//a
    for r in _candidates(p, q, s, t, d, m):
        P, M = p-r, m+r
        e = s*t-P*M
        plan = _build(a, b, P, q, s, t, M, flip)
        if plan is not None:
            return replace(plan, cut=r)
        k, z = divmod(s, P)
        j = z*t//P
        if (t <= P and k and 0 < e < j and d*e >= j and k+1 >= j
                and d*(q-M)+1 >= k+j-1):
            return Plan(a, b, P, q, s, t, k+1-j, False, flip, True, r)
    return None


def bounds(A, B, u, v):
    """Return an upper bound and an indexed packing, or (None, None)."""
    W, H, a, b, _ = normalized(A, B, u, v, 1)
    a, b = sorted((a, b))
    x, y = _profile(W, a, b), _profile(H, a, b)
    if x is None or y is None:
        return None, None
    flip = x < y
    (p, s), (q, t) = (y, x) if flip else (x, y)
    m = min(q, s*t//p)
    top = (b//a)*(p+s)*(q+t)+p+s+t+m
    plan = (_build(a, b, p, q, s, t, m, flip)
            or _build(a, b, q, p, t, s, p-q+m, not flip))
    if plan:
        return plan.count, plan
    plan = Plan(a, b, p, q, s, t, 0, False, flip)
    e = s*t-p*m
    d = b//a
    k, z = divmod(s, p)
    j = z*t//p
    if m < q:
        exact = (_with_strip(a, b, p, q, s, t, m, flip)
                 or _with_strip(a, b, q, p, t, s, p-q+m, not flip))
        if exact is not None:
            return exact.count, exact
    if (e == 1 and k and j >= 2 and p == m+2 and j == t-1
            and q == p-1 and d >= k+1):
        exact = Plan(a, b, p, q, s, t, 0, False, flip, last_phase=True)
        return exact.count, exact
    # Here the simple construction is one below the target. Theorem 1.2
    # decides all remaining unit-remainder cases in its domain.
    if (m == q or e == 0 or not _possible(p, q, s, t, d, m, e)
            or (k and e == 1 and j >= 2)):
        top -= 1
    return top, plan


def split_grids(A, B, u, v):
    """The 17-grid construction for the subfamily checked in Lean."""
    W, H, a, b, _ = normalized(A, B, u, v, 1)
    a, b = sorted((a, b))
    x, y = _profile(W, a, b), _profile(H, a, b)
    if x is None or y is None:
        return None
    flip = x < y
    (p, s), (q, t) = (y, x) if flip else (x, y)
    d, c = divmod(b, a)
    z = s-p
    if d < 2 or t != 3 or q < 6 or not (2*p < 3*z and z < p):
        return None
    D = d*p+1
    P, Z, T, U = p*b, z*b, D*a, d*z*a
    width = P+Z+T
    height = (8*d+2)*a+3*c
    half = (
        Grid(0, 0, b, a, z, 3*d+1),
        Grid(Z, 0, b, a, p, 2*d+1),
        Grid(P+Z, 0, a, b, D, 2),
        Grid(Z+T, 2*b, b, a, p, 2*d+1),
        Grid(Z, (2*d+1)*a, a, b, D, 1),
        Grid(0, (3*d+1)*a, a, b, d*z, 1),
        Grid(U, (3*d+1)*a+c, b, a, z, d),
        Grid(U+Z, (3*d+1)*a+c, a, b, D-d*z, 1))
    other = tuple(Grid(width-g.x-g.w*g.columns, height-g.y-g.h*g.rows,
                       g.w, g.h, g.columns, g.rows) for g in half)
    out = half+other+(Grid(0, height, b, a, 2*p+z, d*(q-5)-1),)
    if flip:
        return tuple(Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in out)
    return out


def verify(A, B, u, v, n, plan):
    """Check the canonical record, including the count, without expansion."""
    normalized(A, B, u, v, n)
    if type(plan) is not Plan:
        return False
    fields = vars(plan)
    if fields.keys() != Plan.__annotations__.keys():
        return False
    if any(type(fields[k]) is not typ for k, typ in Plan.__annotations__.items()):
        return False
    return plan == bounds(A, B, u, v)[1] and n <= plan.count
