"""Packing and exclusion for the many-winding test in pallet loading.

Use bounds(A,B,u,v) on the original dimensions. Layout.upper is an upper
bound. Layout.lower is a verified count using an indexed layout (or zero
when the construction does not fit). Coordinates are in normalized units.
"""
from dataclasses import dataclass, fields
from math import gcd

from cyclic import Grid


def _ceil(n, d):
    return -(-n//d)


@dataclass(frozen=True)
class Layout:
    W: int
    H: int
    a: int
    b: int
    beta: int
    z: int
    h: int
    q: int
    L: int
    tau: int
    gamma: int
    x: int
    T: int
    transpose: bool

    @property
    def D(self):
        return self.gamma*self.a+self.T*self.L-self.y

    @property
    def y(self):
        return self.L-self.x

    @property
    def F(self):
        return self.q*self.L-self.h*self.tau

    @property
    def Q(self):
        return (self.W+self.D)//self.b

    @property
    def N(self):
        return (self.W*self.H-self.D*self.F)//(self.a*self.b)

    @property
    def excess(self):
        return ((self.W*self.H-self.D*self.F)//self.b) % self.a

    @property
    def target(self):
        return self.T*self.h*self.tau

    @property
    def threshold(self):
        """The width requirement on target-congruent boards."""
        m = self.h*self.z+self.q
        return _ceil((m+self.beta)*self.w-self.T*self.h*self.z, self.beta)

    @property
    def r(self):
        return (self.gamma+1)*(self.T-1)

    @property
    def restricted_loss(self):
        n = self.h*(self.T-2)
        return max(self.h*self.tau*d-self.y*_ceil(d, self.z)
                   for d in (n, min(n, self.z), n//self.z*self.z) if d > 0)

    @property
    def loss(self):
        return max(0, self.restricted_loss)

    def _pure(self, gap):
        """Would an excess at most target-gap require d=0?"""
        p = self.a-self.T*self.L+self.y
        t = (self.T-2)*self.tau
        c = self.z-self.beta
        for extra in (0,self.x):
            length = p+extra
            available = self.gamma*length+extra
            charge = min(length+gap-t, self.h*(length+gap-self.h*t))
            if self.q*available < c*charge:
                return True
        return self.r*self.q*self.y < c*(self.h*(self.y+gap)-self.restricted_loss)

    @property
    def clean(self):
        return self._pure(0)

    @property
    def force_width(self):
        return self.tau*self.w <= self.a or self.clean

    @property
    def excluded(self):
        if self.excess > self.target:
            return False
        c = self.z-self.beta
        load = self.r*self.q*self.y
        if self.excess < self.target and self._pure(self.target-self.excess):
            return True
        return ((self.force_width and self.Q < self.threshold)
                or load < c*(self.h*self.y-self.loss)
                or self.clean and self.r*self.q < self.h*c)

    @property
    def upper(self):
        return self.N-int(self.excluded)

    @property
    def _kappa(self):
        return self.b//self.a

    @property
    def _R(self):
        return self.z*self._kappa+1

    @property
    def _ch(self):
        return _ceil(self.h, self.r)

    @property
    def _s(self):
        return self.z//self.beta

    @property
    def _O(self):
        return self.q//self.beta-self._ch*(self._s-1)

    @property
    def _M(self):
        return (self.h*self.z+self.q)//self.beta

    @property
    def w(self):
        return self.D*pow(self.b, -1, self.a) % self.a

    @property
    def _end(self):
        return (self.w-self.T)*self._M+self.T*(self.q//self.beta)

    @property
    def _chain_loss(self):
        if (self.z % self.beta or self.q % self.beta or self._O < 0
                or self.Q < self._end+self.T):
            return None
        trim = (self.W-self._end*self.b) % self.a
        return (self.target+self.beta*trim)//self.a

    @property
    def chain(self):
        loss = self._chain_loss
        return (loss is not None and not self.simple
                and (not self.repair or loss <= self._repair_loss))

    @property
    def simple(self):
        """Use the earlier single-step ladder when it gives a better count."""
        if self.Q <= self.q*self.w:
            return False
        return ((not self.repair or self._plain_loss < self._repair_loss)
                and (self._chain_loss is None or self._plain_loss < self._chain_loss))

    @property
    def _plain_loss(self):
        trim = (self.W-self.q*self.w*self.b) % self.a
        e = self.w*self.h*self.tau+trim+(self.beta-1)*(self.W % self.a)
        return e//self.a

    @property
    def _ell(self):
        return self.h*self._R//(self._kappa+1)

    @property
    def _penalty(self):
        return self.y*(self.h*self.z-self._ell)

    @property
    def repair_width(self):
        """Required reserve in Q for the auxiliary construction."""
        return (self._ell+self.q+self.beta)*(self.a+2)

    @property
    def repair(self):
        return (self.q*self.D >= (self.beta-1)*(self.W % self.a)
                and self.Q >= self.repair_width)

    @property
    def _repair_loss(self):
        return _ceil(self.target+self._penalty-self.excess, self.a)

    @property
    def lower(self):
        if self.simple:
            return self.N-self._plain_loss
        if self.chain:
            return self.N-self._chain_loss
        if self.repair:
            return self.N-self._repair_loss
        return 0

    @property
    def exact(self):
        return self.upper == self.lower

    @property
    def slots(self):
        if self.simple:
            return 3*self.q+4
        if self.chain:
            return 3*self._M+1+2*self.h
        if self.repair:
            n = self.q+self._ell
            return n*(self.beta+1)+self.beta*(n+1)+1
        return 0

    def _layer(self, j):
        """Position and complementary margins of layer j in a chain."""
        pack, rem = divmod(j, self.T-1)
        turn, level = self.T-1-rem, self.gamma-pack
        lag = turn*self.L+level*self.a
        left = turn*self.b-lag
        right = self.T*self.b-self.D-self.y-left
        return turn, lag, left, right

    def _symbol(self, i):
        """Earlier large groups, type, margins, shift and extra increment.

        The last value sums the increments above the common w-T term.
        """
        if i < self._O:
            return 0, False, 0, 0, -self.D, (i+1)*self.T
        r, s, c, T = self.r, self._s, self._s-1, self.T
        e, t = divmod(i-self._O, r*s+c)
        size = min(r, self.h-e*r)
        j, pos = divmod(t, s)
        before = (self._O+c*e)*T
        if j:
            prev, old, _, right = self._layer(j-1)
            before += c*(T-prev)
        else:
            prev, old, right = T, self.D+self.y, 0
        if j == size:
            return (e*r+j, False, 0, right, self.y-old,
                    before+(pos+1)*prev)
        turn, lag, left, margin = self._layer(j)
        extra = before+min(pos+1,c)*(prev-turn)
        if pos == c:
            return e*r+j, True, left, margin, self.y, extra
        return e*r+j, False, left, right, self.y+lag-old, extra

    def _chain_cut(self, i):
        x, big, left, right, shift, extra = self._symbol(i)
        base = i*self.beta*(self.b-self.L)+x*self.a
        n = (i+1)*(self.w-self.T)+extra
        at = n*self.b+left
        height = self.beta*(self.b-self.L)+int(big)*self.a
        return base, height, left, right, at, shift

    def _chain_grid(self, i):
        m, g, a, b, W = self._M, self.beta*self.b, self.a, self.b, self.W
        if i < 3*m:
            j, t = divmod(i, 3)
            base, height, left, right, at, shift = self._chain_cut(j)
            if t == 0:
                return Grid(left, base+g, b, a, (at-left)//b, height//a)
            if t == 1:
                return Grid(at+shift, base, b, a, (W-right-at-shift)//b, height//a)
            prev = self._chain_cut(j-1)[4] if j else 0
            return Grid(prev, base, a, b, (at+shift-prev)//a, self.beta)
        if i == 3*m:
            prev = self._chain_cut(m-1)[4]
            return Grid(prev, self.H-g, a, b, (W-prev)//a, self.beta)
        layer, side = divmod(i-3*m-1, 2)
        s = self._s
        j = self._O+(layer+1)*s-1+(layer//self.r)*(s-1)
        base, _, left, right, _, _ = self._chain_cut(j)
        if side:
            return Grid(W-right, base, a, b, right//a, self.z)
        at = base+g-(self.z-self.beta)*(self.b-self.L)
        return Grid(0, at, a, b, left//a, self.z)

    def _cut(self, i, j):
        """Endpoints of one crossing in the auxiliary layout."""
        a, b, q, D, y = self.a, self.b, self.q, self.D, self.y
        rho = self.W % a
        amount = q*D-(self.beta-1)*rho
        prefix = amount+(j-1)*rho if j else 0
        share = amount if j == 0 else rho
        if i < q:
            p = i*D
            low = min(p, prefix+share)-min(p, prefix)
            high = min(p+D, prefix+share)-min(p+D, prefix)
            shift = low-high
            row_phase = -min(D, max(0, prefix-p))
            column_phase = high
        else:
            shift = y if j == 0 else 0
            row_phase = self.T*b-D-y+int(j>0)*y
            column_phase = share-(i-q+1)*shift
        # column_phase is the phase of the outgoing band. Its new start
        # equals the end of the incoming row group, before adding shift.
        k = ((column_phase-row_phase)*pow(b, -1, a)) % a
        base = (i+j+1)*(a+2)*b
        start = base+(row_phase+k*b-base) % (a*b)
        return start, start+shift

    def _repair_grid(self, index):
        a, b, W, H, g = self.a, self.b, self.W, self.H, self.beta
        q, n, k = self.q, self.q+self._ell, self._kappa
        P = self.T*b-self.D-self.y
        def bottom(i):
            if i == n:
                return H-g*b
            return (min(i, q)*k+max(0, i-q)*(k+1))*a
        if index < n*(g+1):
            i, j = divmod(index, g+1)
            left = self._cut(i, j-1)[1] if j else (P if i >= q else 0)
            right = self._cut(i, j)[0] if j < g else W
            base = bottom(i)+(g-j)*b
            return Grid(left, base, b, a, (right-left)//b, (bottom(i+1)-bottom(i))//a)
        index -= n*(g+1)
        if index < g*(n+1):
            j, i = divmod(index, n+1)
            left = self._cut(i-1, j)[0] if i else 0
            right = self._cut(i, j)[1] if i < n else W
            return Grid(left, bottom(i)+(g-1-j)*b, a, b, (right-left)//a, 1)
        return Grid(0, g*b+q*k*a, a, b, P//a, self.h*self.z)

    def _plain_grid(self, index):
        """Earlier common-step layout with a single moving band."""
        a, b, W, q, D = self.a, self.b, self.W, self.q, self.D
        length, rise = self.w*b, b-self.L
        if index < 3*q:
            j, r = divmod(index, 3)
            end = (j+1)*length
            if r == 0:
                return Grid(0, j*rise+b, b, a, end//b, self._kappa)
            if r == 1:
                return Grid(end-D, j*rise, b, a, (W-end+D)//b, self._kappa)
            return Grid(j*length, j*rise, a, b, (length-D)//a, 1)
        if index == 3*q:
            return Grid(q*length, q*rise, a, b, (W-q*length)//a, 1)
        base = q*rise+b
        if index == 3*q+1:
            return Grid(0, base, a, b, (length-D)//a, self.h*self.z)
        if index == 3*q+2:
            return Grid(length-D, base, b, a, self.Q-self.w, self.h*self._R)
        return Grid(0, base+self.h*self._R*a, a, b, W//a, self.beta-1)

    def grid_at(self, i):
        """Read a single slot. None indicates a zero-length run."""
        if type(i) is not int or not 0 <= i < self.slots:
            raise IndexError(i)
        if self.simple:
            g = self._plain_grid(i)
        elif self.chain:
            g = self._chain_grid(i)
        else:
            g = self._repair_grid(i)
        if not g.columns or not g.rows:
            return None
        if self.transpose:
            return Grid(g.y, g.x, g.h, g.w, g.rows, g.columns)
        return g

def _read(W, H, a, b, flip):
    if not 4 <= a < b <= min(W, H):
        return None
    L = b % a
    z, tau = divmod(a, L)
    if not (tau and z >= 2):
        return None
    beta = H*pow(b, -1, a) % a
    F, D = (-H) % b, (-W) % b
    if not (1 <= beta < z and F):
        return None
    m = (H+F)//b-beta
    h, left = divmod(m*L-F, a)
    q = m-h*z
    if (left or min(h, q) <= 0 or m > z*_ceil(L, tau)+1
            or q*L-h*tau != F or h*tau >= L):
        return None
    gamma, rem = divmod(D, a)
    j, x = divmod(rem, L)
    T = j+1
    if not (gamma >= 0 and 3 <= T <= z
            and (T-1)*h*tau < x < L and T*h*tau < b-D-F):
        return None
    return Layout(W, H, a, b, beta, z, h, q, L, tau, gamma, x, T, flip)


def _positive(*values):
    if not all(type(x) is int and x > 0 for x in values):
        raise ValueError("positive integers required")


def bounds(A, B, u, v):
    """Return a compact layout in either order, or None outside the test."""
    _positive(A, B, u, v)
    g = gcd(u, v)
    a, b = sorted((u//g, v//g))
    W, H = A//g, B//g
    plans = (_read(W, H, a, b, False), _read(H, W, a, b, True))
    return min((p for p in plans if p is not None),
               key=lambda p: (p.upper-p.lower, p.upper), default=None)


def decide(A, B, u, v, n):
    """True and False are proved answers. None is inconclusive."""
    _positive(n)
    p = bounds(A, B, u, v)
    if p is not None:
        if n <= p.lower:
            return True
        if n > p.upper:
            return False
    return None


def verify(A, B, u, v, n, p):
    """Check the parameters and count directly, without traversing slots."""
    _positive(n)
    if type(p) is not Layout or any(type(getattr(p, f.name, None)) is not f.type
                                    for f in fields(Layout)):
        return False
    return p == bounds(A, B, u, v) and n <= p.lower
