"""Packing and exclusion for the winding-two test in pallet loading.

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
    transpose: bool

    @property
    def D(self):
        return self.gamma*self.a+self.L+self.x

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
        return (self.W*self.H-self.D*self.F-2*self.h*self.tau*self.b)//(self.a*self.b)

    @property
    def threshold(self):
        """Every packing at count N requires Q at least this large."""
        m = self.h*self.z+self.q
        return _ceil((m+self.beta)*(self._r+1)-2*self.h*self.z, self.beta)

    @property
    def excluded(self):
        return (self.Q < self.threshold
                or (self.gamma+1)*self.q < self.h*(self.z-self.beta))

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
        return _ceil(self.h, self.gamma+1)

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
    def _r(self):
        return self.x*pow(self.L, -1, self.a) % self.a

    @property
    def chain(self):
        return (self.z % self.beta == self.q % self.beta == 0
                and gcd(self.beta, self.a) == 1 and self._O >= 0
                and self.Q >= self.threshold)

    @property
    def _ell(self):
        return self.h*self._R//(self._kappa+1)

    @property
    def _penalty(self):
        return self.y*(self.h*self.z-self._ell)

    @property
    def repair_width(self):
        """Sufficient Q for the auxiliary layout when q>=beta."""
        return (self._ell+self.q+self.beta)*(self.a+2)

    @property
    def repair(self):
        return self.q >= self.beta and self.Q >= self.repair_width

    @property
    def lower(self):
        if self.chain:
            return self.N
        if self.repair:
            return self.N-_ceil(self._penalty, self.a)
        return 0

    @property
    def exact(self):
        return self.upper == self.lower

    @property
    def slots(self):
        if self.chain:
            return 3*self._M+1+2*self.h
        if self.repair:
            n = self.q+self._ell
            return n*(self.beta+1)+self.beta*(n+1)+1
        return 0

    def _symbol(self, i):
        """Return number of earlier wide groups, current type and phases.

        The last field counts the two end blocks up to and including i.
        Each complete chain has r consecutive layers and one final block.
        """
        if i < self._O:
            return 0, False, 0, 0, -self.D, 0
        r, s, c = self.gamma+1, self._s, self._s-1
        e, t = divmod(i-self._O, r*s+c)
        size = min(r, self.h-e*r)
        j, pos = divmod(t, s)
        ends = 2*c*e+min(t+1, c)+max(0, t+1-size*s)
        if j == size:
            return (e*r+j, False, 0, self._P(j-1),
                    -(r-j)*self.a-self.x, ends)
        left = self._P(self.gamma-j)
        if pos == c:
            return e*r+j, True, left, self._P(j), self.y, ends
        if j == 0:
            return e*r, False, left, 0, -self.x, ends
        return e*r+j, False, left, self._P(j-1), self.y-self.a, ends

    def _P(self, t):
        return (self._kappa-t)*self.a

    def _chain_cut(self, i):
        x, big, left, right, shift, ends = self._symbol(i)
        base = i*self.beta*(self.b-self.L)+x*self.a
        n = (i+1)*(self._r-1)+2*min(i+1, self._O)+ends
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
        j = self._O+(layer+1)*s-1+(layer//(self.gamma+1))*(s-1)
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
            row_phase = 2*b-D-y+int(j>0)*y
            column_phase = share-(i-q+1)*shift
        # column_phase is the phase of the outgoing band. Its new start
        # equals the end of the incoming row group, before adding shift.
        k = ((column_phase-row_phase)*pow(b, -1, a)) % a
        base = (i+j+1)*(a+2)*b
        start = base+(row_phase+k*b-base) % (a*b)
        return start, start+shift

    def _repair_grid(self, index):
        a, b, W, H, g = self.a, self.b, self.W, self.H, self.beta
        q, n, R, k = self.q, self.q+self._ell, self._R, self._kappa
        P = 2*b-self.D-self.y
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

    def grid_at(self, i):
        """Read a single slot. None indicates a zero-length run."""
        if type(i) is not int or not 0 <= i < self.slots:
            raise IndexError(i)
        g = self._chain_grid(i) if self.chain else self._repair_grid(i)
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
    gamma, x = divmod(D-L, a)
    if not (gamma >= 1 and h*tau < x < L and 2*h*tau < b-D-F):
        return None
    if (beta*W-m*D) % a != 2*h*tau:
        return None
    return Layout(W, H, a, b, beta, z, h, q, L, tau, gamma, x, flip)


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
