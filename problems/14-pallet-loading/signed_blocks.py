"""Signed peak-block test and indexed ladder for binary pallet loading.

The input order is pallet width, pallet height, tile sides and requested count.
All five are positive integers in the original units. Both wall orders are tried.
See signed-blocks.tex for the proofs.
"""
from dataclasses import dataclass, fields
from math import gcd

from central_hits import _minimum


def _positive(*a):
    if not all(type(x) is int and x > 0 for x in a):
        raise ValueError("positive integers required")


@dataclass(frozen=True)
class Plan:
    W: int
    H: int
    a: int
    b: int
    z: int
    k: int
    L: int
    tau: int
    beta: int
    q: int
    T: int
    gamma: int
    y: int
    flip: bool
    scale: int

    @property
    def D(self):
        return self.gamma*self.a + self.T*self.L - self.y

    @property
    def F(self):
        return self.q*self.L - self.tau

    @property
    def E(self):
        return self.k*self.T*self.tau

    @property
    def Q(self):
        return (self.W + self.D)//self.b

    @property
    def w(self):
        return self.D*pow(self.b, -1, self.a) % self.a

    @property
    def base(self):
        return self.W*self.H - self.D*self.F

    def _robust(self, extra):
        """Test a longer interval of excluded excesses, on the zero-copy branch."""
        v = self.k*self.T + extra//self.tau
        M = 2*v*extra
        c = (self.z-self.beta+self.k-1)//self.k
        return (v <= self.z and self.y > 2*M
                and self.L > max(self.E+extra, self.k*(self.y+self.tau+extra),
                                 self.y+(self.k+3)*M+1)
                and self.b > self.D+self.F+self.E+extra
                and (extra < self.tau
                     or c*(self.L+self.k*self.y-2*self.k*M) > self.k*self.q*self.D))

    @property
    def extra(self):
        """Largest additional excess covered by the exceptional-column proof."""
        if self.gamma or self.z < 2*self.k*self.T:
            return 0
        lo,hi = 0,self.L-self.E
        while hi-lo > 1:
            mid=(lo+hi)//2
            if self._robust(mid):
                lo=mid
            else:
                hi=mid
        return lo

    @property
    def upper(self):
        return (self.base - (self.E+self.extra+1)*self.b)//(self.a*self.b)

    @property
    def lower(self):
        """Zero when this reader has no construction at the given width."""
        if self.beta < self.k:
            return 0
        w = self.w
        if self.Q <= self.q*w:
            return 0
        trim = (self.W - self.q*w*self.b) % self.a
        waste = (w*self.tau + self.k*trim + (self.beta-self.k)*(self.W % self.a))*self.b
        return (self.base - waste)//(self.a*self.b)

    @property
    def exact(self):
        return self.upper == self.lower

    @property
    def slots(self):
        return 3*self.q + 3 + int(self.beta > self.k) if self.lower else 0

    def grid_at(self, i):
        """An implicit grid, or None when the final run is empty.

        A grid is (x, y, tile width, tile height, columns, rows) in original units.
        Slot numbers start at zero.
        """
        if type(i) is not int or not 0 <= i < self.slots:
            raise IndexError(i)
        a, b, k, q, W, D = self.a, self.b, self.k, self.q, self.W, self.D
        w = self.w
        width, rise = w*b, k*b - self.L
        before = (width - D)//a
        j, t = divmod(i, 3)
        if j < q:
            end = (j+1)*width
            if t == 0:
                box = 0, j*rise+k*b, b, a, (j+1)*w, rise//a
            elif t == 1:
                box = end-D, j*rise, b, a, self.Q-(j+1)*w, rise//a
            else:
                box = j*width, j*rise, a, b, before, k
        elif j > q:
            box = 0, self.H-(self.beta-k)*b, a, b, W//a, self.beta-k
        elif t == 0:
            box = q*width, q*rise, a, b, (W-q*width)//a, k
        elif t == 1:
            box = 0, q*rise+k*b, a, b, before, self.z
        else:
            box = width-D, q*rise+k*b, b, a, self.Q-w, (self.z*b+self.tau)//a
        x, y, u, v, c, r = box
        if not c:
            return None
        if self.flip:
            x, y, u, v, c, r = y, x, v, u, r, c
        g = self.scale
        return g*x, g*y, g*u, g*v, c, r


def _read(W, H, a, b, flip, g):
    if not 2 <= a < b <= min(W, H):
        return None
    D, F = -W % b, -H % b
    if not D or not F:
        return None
    beta = H*pow(b, -1, a) % a
    m = (H+F)//b-beta
    if not 1 <= beta < m <= a:
        return None
    # The negative modular minimum gives the second basis vector.
    # Three exact divisions recover the remaining height parameters.
    tau, z = _minimum(-b, a, m-1)
    q, rem = divmod(z*F+m*tau, a)
    if rem or q < 1 or beta >= z:
        return None
    k, rem = divmod(m-z, q)
    L, err = divmod(F+tau, q)
    if (rem or err or k < 1 or a != z*L+k*tau or (k*b-L) % a
            or (z*b+tau) % a):
        return None
    gamma, lam = divmod(D,a)
    T = (lam+L-1)//L
    y = T*L-lam
    E = k*T*tau
    if (T < 4 or y < 1 or L <= max(E, k*(tau+y)) or b <= D+F+E
            or z < k*T or a < k*(lam+E)):
        return None
    c = z-beta
    B = k*gamma+3
    if c <= k*q*B:
        return None
    if c*(a//k-lam-E+tau) <= k*q*gamma*(a-k*lam):
        return None
    # A vacant residue between each pair of negative signs costs nothing.
    # Otherwise use the average on those intervals.
    P = a//k-L
    if a <= (k*T-2)*L+k*D and ((c+k-1)//k)*(P+y) <= q*(B*P+D):
        return None
    return Plan(W, H, a, b, z, k, L, tau, beta, q, T, gamma, y, flip, g)


def bounds(A, B, a, b):
    """Return a checked obstruction and any associated ladder in either order."""
    _positive(A, B, a, b)
    g = gcd(a, b)
    u, v = sorted((a//g, b//g))
    W, H = A//g, B//g
    choices = (_read(W,H,u,v,False,g), _read(H,W,u,v,True,g))
    return min((p for p in choices if p is not None),
               key=lambda p:(p.upper, -p.lower), default=None)


def decide(A, B, a, b, n):
    """True and False are proved decisions. None is inconclusive."""
    _positive(n)
    p = bounds(A, B, a, b)
    if p is None:
        return None
    if n > p.upper:
        return False
    return True if n <= p.lower else None


def verify(A, B, a, b, n, p):
    """Check an affirmative arithmetic certificate without iterating the slots."""
    _positive(A, B, a, b, n)
    if type(p) is not Plan or any(type(getattr(p, f.name, None)) is not f.type
                                 for f in fields(Plan)):
        return False
    return p == bounds(A, B, a, b) and n <= p.lower


def _word(p, width):
    numbers = (p.W,p.H,p.a,p.b,p.z,p.k,p.L,p.tau,p.beta,p.q,p.T,p.gamma,p.y,p.scale)
    return ''.join(format(x, f'0{width}b') for x in numbers)+str(int(p.flip))


def encode(A, B, a, b):
    """The canonical word for the indexed construction, or None."""
    p = bounds(A,B,a,b)
    if p is None or not p.lower:
        return None
    return _word(p,max(A,B,a,b).bit_length())


def verify_bits(A, B, a, b, n, word):
    """Reject malformed words including truncation or padding."""
    _positive(A,B,a,b,n)
    width=max(A,B,a,b).bit_length()
    if type(word) is not str or len(word)!=14*width+1:
        return False
    p=bounds(A,B,a,b)
    return p is not None and n<=p.lower and word==_word(p,width)

