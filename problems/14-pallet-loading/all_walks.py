"""Fast joint pricing of all windings at a strict excess.

Use bounds(A,B,x,y) or decide(A,B,x,y,n) on the original binary integers.
A returned record gives an upper bound. Its exact flag indicates a matching
construction, by direct grid access when small and by schedule when long.
"""
from dataclasses import dataclass, fields
from fractions import Fraction
from math import gcd, isqrt

from gap_return import _data
from layered_flows import Layout
from turns import _min_residue
from three import floor_hull


def _moments(n, a, p, t):
    """Sum y_i, i*y_i and choose(y_i,2), y_i=floor((p*i+t)/a), i < n."""
    stack = []
    while n > 0:
        q, p = divmod(p, a)
        r, t = divmod(t, a)
        m = ((n-1)*p+t)//a
        stack.append((n, q, r, m))
        if m == 0:
            break
        n, a, p, t = m, p, a, a-t+p-1
    f = w = c = 0
    while stack:
        n, q, r, m = stack.pop()
        t1 = n*(n-1)//2
        t2 = t1*(2*n-1)//3
        f, w, c = n*m-f, m*t1-c, n*m*(m-1)//2-w
        c += q*w+r*f+(q*q*t2+(2*r-1)*q*t1+(r*r-r)*n)//2
        f += q*t1+r*n
        w += q*t2+r*t1
    return f, w, c


def _counts(a, b, D, n):
    """Sum C_i and (i-1)C_i for 1 <= i <= n."""
    f, w, _ = _moments(n, a, b, b-1)
    g, z, _ = _moments(n, a, b, b-D-1)
    return f-g, w-z


def _arg_min(p, l, r):
    """An integer minimizer of a polynomial of degree at most three."""
    best = min((p(l), l), (p(r), r))
    if l == r:
        return best[1]
    y0, y1, y2, y3 = (p(i) for i in range(4))
    a = (y3-3*y2+3*y1-y0)//6
    b = (y2-2*y1+y0)//2-3*a
    c = y1-y0-a-b
    if a:
        disc = b*b-3*a*c
        if disc <= 0:
            return best[1]
        root = (isqrt(disc)-b)//(3*a)
    elif b > 0:
        root = -c//(2*b)
    else:
        return best[1]
    for v in range(max(l, root-1), min(r, root+2)+1):
        best = min(best, (p(v), v))
    return best[1]


def _vertices(b, D, a, j0):
    """Minimizing denominators for the ratio (s-j)/distance."""
    for sign in (-1, 1):
        for i, level in floor_hull(sign*b, sign*(b-D), a, j0-2):
            j = i+1
            yield j, sign*(j*b-D)-a*level


@dataclass(frozen=True)
class _Test:
    p: Layout
    D: int
    cap: int
    low: int
    high: int
    vtx: tuple

    def _trial(self, s, use_D):
        """Return a minimum margin numerator and a supporting slope numerator."""
        p = self.p
        P, Q = s.numerator, s.denominator
        j, delta = max(self.vtx, key=lambda x: Fraction(P-Q*x[0], x[1]))
        if use_D:
            C, T = self.D, self.D*j
        else:
            total, wt = _counts(p.a, p.b, self.D, max(0, P//Q-1))
            C, T = delta*total, delta*(2*total+wt)

        def line(v, y):
            A = 2*v-1+(2*p.d+1)*(v-p.h)
            f = p.L*(p.z-p.beta)-p.k*A*y
            charge = p.h*(p.E-v*p.tau-y)
            load = p.k*(p.q*p.L+y)
            slope = f*(p.h*delta-charge)-load*C
            intercept = f*(charge*j-delta*v)+load*T
            return slope*P+intercept*Q, slope

        return self._minimum(line)

    def _minimum(self, line):
        """Minimize at both endpoints y=Lu of the allowed vertical segment."""
        p = self.p
        cut = (p.E-self.cap)//p.tau
        best = min(line(p.h, 0), line(self.high, 0))
        v = _arg_min(lambda x: line(x, self.cap)[0], p.h, cut)
        best = min(best, line(v, self.cap))
        if cut < self.high:
            def last(x):
                return line(x, p.E-x*p.tau)
            v = _arg_min(lambda x: last(x)[0], cut+1, self.high)
            best = min(best, last(v))
        return best

    def ready(self):
        p = self.p

        def number(v, y):
            A = 2*v-1+(2*p.d+1)*(v-p.h)
            return p.L*(p.z-p.beta)-p.k*A*y, 0

        return self._minimum(number)[0] > 0

    def passes(self, s):
        if not Fraction(self.high, self.p.h) < s <= self.low:
            return False
        return self._trial(s, False)[0] > 0 or self._trial(s, True)[0] > 0

    def search(self):
        p = self.p
        # The unscaled criterion corresponds to this useful first candidate.
        first = Fraction(p.B, p.h*p.tau)
        if self.passes(first):
            return first
        mu = (self.D+p.a-1)//p.a
        H = p.L*(p.z-p.beta)*p.h*(p.a+p.E)
        H += p.k*(p.L*p.q+self.cap)*max(self.D, p.a*p.a*mu)
        for cap in (False, True):
            l, r = Fraction(self.high, p.h), Fraction(self.low)
            for _ in range((p.a*H*H).bit_length()):
                mid = (l+r)/2
                value, slope = self._trial(mid, cap)
                if value > 0:
                    return mid
                if slope == 0:
                    break
                if slope > 0:
                    l = mid
                else:
                    r = mid
        return None


@dataclass(frozen=True)
class Joint:
    """Coordinates are normalized. Grid axes follow the original input."""
    layout: Layout
    numerator: int
    denominator: int

    @property
    def upper(self):
        return self.layout.upper

    @property
    def exact(self):
        return self.layout.exact

    @property
    def slots(self):
        return self.layout.slots

    def grid_at(self, i):
        return self.layout.grid_at(i)


def _problem(W, H, a, b, flip):
    data = _data(W, H, a, b)
    if data is None:
        return None
    t, _, beta, steps = data
    D, F, E = t.D, t.F, t.error
    k, z, L, tau, q, h = (steps.k, steps.z, steps.L, steps.tau,
                           steps.q, steps.layers)
    theta = h*tau
    if not theta <= E < min(D, b-D-F):
        return None
    B = min(_min_residue(sign*b, -sign*D, a, 1, a, theta)[0]
            for sign in (-1, 1))
    if E >= B:
        return None
    J = E//theta
    j0 = 1+(D*pow(b, -1, a)-1) % a
    if h*j0 <= E//tau:
        return None
    U = (E-theta)//L
    d = h+(k*b-L)*(q+U)//(z*b+tau)
    # Carry the two conventional fields used by the companion Layout type.
    S = _min_residue(b, -D, a, 1, J, theta)[0]
    Z = _counts(a, b, D, J-1)[0]
    record = Layout(W, H, a, b, beta, k, L, z, tau, h, q, E, B, S, Z,
                    d, False, flip)
    test = _Test(record, D, L*U, j0, E//tau, tuple(_vertices(b,D,a,j0)))
    return test if test.ready() else None


def _check(*values):
    if not all(type(x) is int and x > 0 for x in values):
        raise ValueError("positive integers required")


def _test(A, B, x, y, flip):
    _check(A, B, x, y)
    g = gcd(x, y)
    a, b = sorted((x//g, y//g))
    W, H = (B//g, A//g) if flip else (A//g, B//g)
    return _problem(W, H, a, b, flip)


def bounds(A, B, x, y):
    """Test both axis orders. None means inconclusive."""
    choices = []
    for flip in (False, True):
        test = _test(A, B, x, y, flip)
        if test is None:
            continue
        s = test.search()
        if s is not None:
            choices.append(Joint(test.p, s.numerator, s.denominator))
    return min(choices, key=lambda p: (p.upper, not p.exact), default=None)


def decide(A, B, x, y, n):
    """A proved positive or negative answer, or None for no conclusion."""
    _check(n)
    p = bounds(A, B, x, y)
    if p is None:
        return None
    if n > p.upper:
        return False
    return True if p.exact else None


def _width(A, B, x, y):
    return 15*max(A,B,x,y).bit_length()+5


def _typed(p, cls):
    return type(p) is cls and all(type(getattr(p, f.name, None)) is f.type
                                  for f in fields(cls))


def check_bound(A, B, x, y, plan):
    """Verify a single rational cutoff without searching for one."""
    if not _typed(plan, Joint) or not _typed(plan.layout, Layout):
        return False
    _check(A, B, x, y)
    m = _width(A, B, x, y)
    if not all(t > 0 and t.bit_length() <= m
               for t in (plan.numerator, plan.denominator)):
        return False
    z = _test(A, B, x, y, plan.layout.transpose)
    return (z is not None and z.p == plan.layout
            and z.passes(Fraction(plan.numerator, plan.denominator)))


def verify(A, B, x, y, n, plan):
    """Verify an affirmative certificate without visiting a grid."""
    _check(n)
    return check_bound(A, B, x, y, plan) and plan.exact and n <= plan.upper


def encode(A, B, x, y, plan):
    """One axis flag and two fixed-length binary fields."""
    if not check_bound(A, B, x, y, plan):
        raise ValueError("certificate does not apply")
    m = _width(A, B, x, y)
    return (str(int(plan.layout.transpose))+format(plan.numerator, f"0{m}b")
            +format(plan.denominator, f"0{m}b"))


def read(A, B, x, y, bits):
    """Decode and verify the upper bound. Check exact before using a lower count."""
    _check(A, B, x, y)
    m = _width(A, B, x, y)
    if type(bits) is not str or len(bits) != 2*m+1 or set(bits)-{"0","1"}:
        return None
    P, Q = int(bits[1:1+m], 2), int(bits[1+m:], 2)
    if not min(P,Q):
        return None
    t = _test(A, B, x, y, bits[0]=="1")
    if t is None or not t.passes(Fraction(P,Q)):
        return None
    return Joint(t.p, P, Q)


def schedule(A, B, x, y):
    """Indexed geometry from the long-board construction."""
    from gap_schedule import GapSchedule
    p = bounds(A, B, x, y)
    if p is None or not p.layout.long:
        raise ValueError("a matching long-board proof is required")
    out = GapSchedule(A, B, x, y)
    if out.count != p.upper:
        raise ArithmeticError("construction and proof disagree")
    return out
