"""Layered projection criterion for identical rectangles in either orientation.

The return value None is inconclusive. Use integer dimensions in either order.
A verified Layout certifies its bound. Equality follows when exact is true.
"""
from dataclasses import dataclass, fields
from math import gcd, isqrt

from cyclic import Grid
from gap_return import _data
from turns import _min_residue


def _floors(n, a, p, t):
    """Sum floor((p*i+t)/a) on 0 <= i < n."""
    ans, sign = 0, 1
    while n:
        r, p = divmod(p, a)
        s, t = divmod(t, a)
        ans += sign*(r*n*(n-1)//2 + s*n)
        m = (p*(n-1)+t)//a
        if not m:
            break
        ans += sign*n*m
        sign = -sign
        n, a, p, t = m, p, a, a-t+p-1
    return ans


def _positive(p, l, r):
    """Strict positivity on [l,r] for an integer cubic or lower degree."""
    if l > r:
        return True
    if p(l) <= 0 or p(r) <= 0:
        return False

    y0, y1, y2, y3 = map(p, range(4))
    a = (y3-3*y2+3*y1-y0)//6
    b = (y2-2*y1+y0)//2-3*a
    c = y1-y0-a-b
    if a:
        # Critical point with positive second derivative, if present.
        disc = b*b-3*a*c
        if disc <= 0:
            return True
        root = (isqrt(disc)-b)//(3*a)
    elif b > 0:
        root = -c//(2*b)
    else:
        return True
    # Using the integer square root changes the floor by at most one.
    return all(p(v) > 0 for v in range(max(l, root-1), min(r, root+2)+1))


def _clip(l, r, p, cap):
    """Intervals on which min(p,cap) is one polynomial. p is monotone."""
    if l > r:
        return
    constant = lambda v: cap
    left, right = p(l) <= cap, p(r) <= cap
    if left == right:
        yield l, r, p if left else constant
        return
    i, j = l, r
    while i+1 < j:
        mid = (i+j)//2
        if (p(mid) <= cap) == left:
            i = mid
        else:
            j = mid
    yield l, i, p if left else constant
    yield j, r, p if right else constant


def _pieces(h, tau, V, S, D, mu, Z):
    """The polynomial returned is h times the available offset count."""
    yield h, min(2*h-1, V), lambda v: 0
    linear = lambda v: h*Z*(S-tau*v)
    quadratic = lambda v: mu*(v-h)*(S-tau*v)
    end = min(V, h+h*Z//mu)
    top = (S+h*tau)//(2*tau)
    yield from _clip(2*h, min(top, end), quadratic, h*D)
    yield from _clip(max(2*h, top+1), end, quadratic, h*D)
    yield from _clip(max(2*h, end+1), V, linear, h*D)


def _capacity(E, D, c, k, L, h, tau, q, S, d, mu, Z):
    """Check both endpoints of the concave polynomial in u."""
    cap = ((E-h*tau)//L)*L
    cut = (E-cap)//tau
    for lo, hi, p in _pieces(h, tau, E//tau, S, D, mu, Z):
        def lower(v):
            return h*c*(S-E)-k*q*p(v)

        def upper(v, y):
            A = 2*v-1+(2*d+1)*(v-h)
            return h*(L*c-k*A*y)*(S-E+y)-k*(q*L+y)*p(v)

        if not (_positive(lower, lo, hi)
                and _positive(lambda v: upper(v, cap), lo, min(hi, cut))
                and _positive(lambda v: upper(v, E-v*tau), max(lo, cut+1), hi)):
            return False
    return True


@dataclass(frozen=True)
class Layout:
    W: int
    H: int
    a: int
    b: int
    beta: int
    k: int
    L: int
    z: int
    tau: int
    h: int
    q: int
    E: int
    B: int
    S: int
    Z: int
    d: int
    allocation: bool
    transpose: bool

    @property
    def upper(self):
        D, F = -self.W % self.b, -self.H % self.b
        N = (self.W*self.H-D*F-self.E*self.b)//(self.a*self.b)
        return N-int(not self.allocation)

    @property
    def long(self):
        return self.b >= 4*self.a**3 and self.W >= 800*self.a**4*self.b

    @property
    def small(self):
        """The first shift can differ from the repeated shift."""
        a, b, W = self.a, self.b, self.W
        D = -W % b
        J = self.E//(self.h*self.tau)
        v = (D*pow(b, -1, a)-1) % a+1
        last = (J+(self.q-1)*v)*b
        if W < last:
            return False
        delta, r = (J*b-D) % a, (W-last) % a
        excess = (J*self.h*self.tau + delta*(self.h*self.z+self.k)
                  + self.k*r + (self.beta-self.k)*(W % a))
        return excess == self.E + (0 if self.allocation else a)

    @property
    def exact(self):
        return self.long or self.small

    @property
    def slots(self):
        return 3*self.q+4 if self.small else 0

    def grid_at(self, i):
        """A normalized grid of the short construction or an empty slot."""
        if type(i) is not int or not 0 <= i < self.slots:
            raise IndexError(i)
        a, b, W, k, q = self.a, self.b, self.W, self.k, self.q
        D = -W % b
        J = self.E//(self.h*self.tau)
        v = (D*pow(b, -1, a)-1) % a+1
        g, l = k*b, k*b-self.L
        nx = (J*b-D)//a
        if i < 3*q:
            j, part = divmod(i, 3)
            x = (J+j*v)*b
            if part == 0:
                out = Grid(0, g+j*l, b, a, x//b, l//a)
            elif part == 1:
                out = Grid(x-D, j*l, b, a, (W-x+D)//b, l//a)
            else:
                end = x+v*b-D if j+1 < q else W
                out = Grid(x, (j+1)*l, a, b, (end-x)//a, k)
        else:
            base = q*l+g
            rows = (self.h*self.z*b+self.h*self.tau)//a
            if i == 3*q:
                out = Grid(0, 0, a, b, nx, k)
            elif i == 3*q+1:
                out = Grid(0, base, a, b, nx, self.h*self.z)
            elif i == 3*q+2:
                out = Grid(J*b-D, base, b, a, (W-J*b+D)//b, rows)
            else:
                out = Grid(0, base+rows*a, a, b, W//a, self.beta-k)
        if not out.columns or not out.rows:
            return None
        if self.transpose:
            return Grid(out.y, out.x, out.h, out.w, out.rows, out.columns)
        return out


def _read(W, H, a, b, flip):
    data = _data(W, H, a, b)
    if data is None:
        return None
    t, _, beta, s = data
    D, F, E = t.D, t.F, t.error
    k, z, L, tau, q, h = s.k, s.z, s.L, s.tau, s.q, s.layers
    theta = h*tau
    if not theta <= E < min(D, b-D-F, a):
        return None
    B, w = min(_min_residue(sign*b, -sign*D, a, 1, a, theta)
               for sign in (-1, 1))
    if E > B or (E == B and (w*b-D) % a):
        return None
    J = E//theta
    last = J-int(E == B)
    S = _min_residue(b, -D, a, 1, last, theta)[0] if last else theta+a
    Z = _floors(J-1, a, b, b-1)-_floors(J-1, a, b, b-D-1)
    mu = (D+a-1)//a
    U = (E-theta)//L
    d = h+(k*b-L)*(q+U)//(z*b+tau)
    if not _capacity(E, D, z-beta, k, L, h, tau, q, S, d, mu, Z):
        return None
    rho = W % a
    if rho == 0:
        ok = q*D % a == 0
    else:
        due = beta//k*rho
        ok = beta % k == 0 and q*D >= due and (q*D-due) % a == 0
    return Layout(W, H, a, b, beta, k, L, z, tau, h, q, E, B, S, Z,
                  d, E == B and ok, flip)


def _check(*values):
    if not all(type(x) is int and x > 0 for x in values):
        raise ValueError("positive integers required")


def bounds(A, B, x, y):
    """Compute the stronger bound in either order of normalized walls."""
    _check(A, B, x, y)
    g = gcd(x, y)
    a, b = sorted((x//g, y//g))
    W, H = A//g, B//g
    choices = (_read(W, H, a, b, False), _read(H, W, a, b, True))
    return min((p for p in choices if p is not None),
               key=lambda p: (p.upper, not p.exact), default=None)


def decide(A, B, x, y, n):
    """Return True or False on a proof, None if no conclusion follows."""
    _check(n)
    p = bounds(A, B, x, y)
    if p is None:
        return None
    if n > p.upper:
        return False
    return True if p.exact else None


def verify(A, B, x, y, n, plan):
    """Accept a canonical affirmative certificate on the original input."""
    _check(n)
    if type(plan) is not Layout or any(type(getattr(plan, f.name, None)) is not f.type
                                       for f in fields(Layout)):
        return False
    return plan == bounds(A, B, x, y) and plan.exact and n <= plan.upper


def schedule(A, B, x, y):
    """Indexed geometry from the earlier long-board construction."""
    from gap_schedule import GapSchedule
    p = bounds(A, B, x, y)
    if p is None or not p.long:
        raise ValueError("the layered criterion requires a long-board match")
    out = GapSchedule(A, B, x, y)
    if out.count != p.upper:
        raise ArithmeticError("construction and proof disagree")
    return out
