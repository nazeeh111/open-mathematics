"""The four optima in Fractional pallet loading, with indexed certificates.

Use recognize(A,B,x,y,n) on positive integers in physical units. It returns
None outside the theorem or a Plan, which proves the exact capacity.
verify checks the plan. decide compares n with capacity. Indices start at
zero. Repeated occurrences add their weights. Box ends are exclusive.
No public entry point expands the board or its lists.
"""

from fractions import Fraction
from math import gcd
from typing import NamedTuple


def _profile(z, q, u, delta, v, eta):
    """Maximum new length of a sum fitting in z.

    The short side changes from q*u+delta to q*v+eta, and similarly
    for q+1. One of the two boards is canonical.
    """
    k, end = z//((q+1)*u+delta), z//(q*u+delta)
    best = k*((q+1)*v+eta)
    start = k+1
    if start > end:
        return best
    if eta == 1 and u >= v*delta:
        # Last partial block and the preceding complete block.
        score = (z-end*delta)//u
        m = (z-(score+1)*u)//delta
        best = max(best, end+v*score)
        if m >= start:
            best = max(best, m+v*(score+1))
        return best
    # Source is canonical. The first block has the greatest peak.
    score = (z-start)//u
    return max(best, min(z-score*u, end)*eta+v*score)


def _score(z, q, d):
    """Maximum q*i+(q+1)*j on the canonical board."""
    a, b = q*d+1, (q+1)*d+1
    k = z//b
    return max((q+1)*k, (z-k-1)//d) if z >= (k+1)*a else (q+1)*k


def _runs(q, d, ell, i):
    """The rotated string. True denotes a long interval of width b."""
    p = q+1
    if i+ell <= d:
        return ((False, p*i), (True, q*ell), (False, p*(d-i-ell)))
    return ((True, q*(ell+i-d)), (False, p*(d-ell)), (True, q*(d-i)))


class Plan(NamedTuple):
    f: int
    q: int
    d: int
    ell: int
    u: int
    delta: int
    scale: int
    width: int
    height: int
    transpose: bool

    @property
    def r(self):
        return (self.f+1)//2

    @property
    def t(self):
        return self.r*self.d+self.ell

    @property
    def a(self):
        return self.q*self.d+1

    @property
    def b(self):
        return (self.q+1)*self.d+1

    @property
    def target(self):
        return (self.f*self.q+self.q+1)*self.t

    @property
    def values(self):
        """Product price, longer-wall rows, placement weight, whole tiles.

        The opposite projection also attains target. For a transposed
        board the longer-wall rows run along physical columns.
        """
        loss = Fraction(self.ell, self.a)
        N = self.target
        return N, N-loss/(self.q+1), N-loss, N-1

    @property
    def denominator(self):
        """Every placement occurrence has weight 1/denominator."""
        return self.r*(self.r-1)*self.a

    @property
    def occurrences(self):
        return self.denominator*self.target-self.r*(self.r-1)*self.ell

    def _lift(self, z):
        if self.u == self.d and self.delta == 1:
            return self.scale*z
        return self.scale*_profile(z, self.q, self.d, 1, self.u, self.delta)

    def _prefix(self, z):
        return _profile(z//self.scale, self.q, self.u, self.delta, self.d, 1)

    def _tile(self, x, y, horizontal):
        X, Y = self._lift(x), self._lift(y)
        a = (self.q*self.u+self.delta)*self.scale
        b = a+self.u*self.scale
        w, h = (b, a) if horizontal else (a, b)
        return (Y, X, h, w) if self.transpose else (X, Y, w, h)

    def whole(self, i):
        """One tile in a packing of target-1 whole tiles."""
        if type(i) is not int or not 0 <= i < self.target-1:
            raise IndexError("whole tile index outside packing")
        q, t = self.q, self.t
        if i < self.f*q*t:
            row, col = divmod(i, q*t)
            return self._tile(col*self.b, row*self.a, True)
        return self._tile((i-self.f*q*t)*self.a, self.f*self.a, False)

    def _complete(self, i):
        q, d, ell, r = self.q, self.d, self.ell, self.r
        p, a = q+1, self.a
        z = (True, q*(r-2)*d)
        if i == 0:
            return ((True, q*(d+ell)), (False, p*d), z)
        i -= 1
        if i < a-q*ell:
            return ((False, p*d), (True, q*(d+ell)), z)
        i -= a-q*ell
        if i < q*d:
            return ((True, q*d), (False, p*ell)) + _runs(q, d, ell, i//q) + (z,)
        i -= q*d
        if i < (r-2)*a:
            j = i//a
            return ((True, q*((j+2)*d+ell)), (False, p*d), (True, q*(r-3-j)*d))
        i -= (r-2)*a
        return ((False, p*d), (True, i), (False, 1), (True, q*ell-1-i),
                (False, p*d), z)

    def occurrence(self, i):
        """One tile of the fractional optimum. Repetitions add weights."""
        if type(i) is not int or not 0 <= i < self.occurrences:
            raise IndexError("weighted occurrence outside packing")
        q, d, ell, r = self.q, self.d, self.ell, self.r
        a, b, t = self.a, self.b, self.t
        first = r*a-q*ell
        length = 2*q*(t-d)+(q+1)*d
        special = length-2*a+b
        unit, offset = divmod(i, r*(r-1))
        j, slot = divmod(offset, r-1)
        if unit >= first*length+q*ell*special:
            strip, k = divmod(unit-first*length-q*ell*special, q*t)
            gap = q*d+strip+1 if strip < q*ell-1 else q*t
            x = b*k+(d if k >= gap else 0)
            y = 2*j*a if slot < j else (2*j+1)*a+d
            return self._tile(x, y, True)
        if unit < first*length:
            strip, k = divmod(unit, length)
        else:
            strip, k = divmod(unit-first*length, special)
            strip += first
        x = 0
        for horizontal, repeat in self._complete(strip):
            count = repeat*(2 if horizontal else 1)
            width = b if horizontal else a
            if k < count:
                if horizontal:
                    col, parity = divmod(k, 2)
                    y = (2*j+parity)*a+(d if slot < j else 0)
                else:
                    col = k
                    y = (2*j+int(slot < j))*a
                return self._tile(x+col*width, y, horizontal)
            x += repeat*width
            k -= count
        raise ArithmeticError("inconsistent strip count")

    def row(self, k):
        """Three weighted starts at index k, including zero entries.

        Records give position along the short wall, flag for a horizontal
        tile relative to the long wall, and weight.
        """
        if type(k) is not int or not 0 <= k <= self.f:
            raise IndexError("start index outside row model")
        q, d = self.q, self.d
        p, a, b = q+1, self.a, self.b
        lam = Fraction(q*self.ell, a)
        v = b*lam if k == self.f else p*d*(1-k%2)
        z = q*((k+1)//2)*d+(lam/p if k == self.f else 0)
        x = q*self.t-Fraction(q*v, p)-z
        y = self._lift(k*a)
        return ((y, True, x), (self._lift(k*a+d), True, z), (y, False, v))

    def column(self, short, i):
        """An interval in the opposite projection.

        Returns (lower endpoint along long wall, interval length, weight).
        short=True selects width a, False selects width b.
        """
        q, r, d, t = self.q, self.r, self.d, self.t
        p, a, b = q+1, self.a, self.b
        if type(short) is not bool or type(i) is not int:
            raise ValueError("invalid projection lookup")
        if not 0 <= i < (p*t if short else r*q*t):
            raise IndexError("projection index outside list")
        if short:
            k, slot = divmod(i, p)
            group = k//(r+1) if k < (r+1)*self.ell else (k-self.ell)//r
            return self._lift(q*b*k+group+slot*a), (q*self.u+self.delta)*self.scale, 1
        line, slot = divmod(i, q*t)
        # A gap precedes slot q*(r*j+min(j,ell)+min(line+1,m_j)).
        k = slot//q
        through = max(0, min(self.ell, (k-line-1)//(r+1)+1))
        h = min(line+1, r-1)
        through += max(0, min(d, (k-self.ell-h)//r+1)-self.ell)
        where = self._lift(b*slot+through)
        return where, (p*self.u+self.delta)*self.scale, Fraction(self.f, r)

    def _axis_factors(self, z):
        a, b, d = self.a, self.b, self.d
        k, x = divmod(z, b)
        first = a*k+max(0, x-d)
        return first, z-first

    def _height_factors(self, z):
        a, d, f = self.a, self.d, self.f
        ends = int(z >= a)+int(z > f*a+d)
        j = min(f, max(0, (z-d)//a))
        odd = (j+1)//2
        done = min(f-1, max(0, z//a-1))
        k = done+1
        early = min(k-1, max(0, (z-1-k*a)//d)) if k < f else 0
        P = a*ends+d*(j//2)+(a-d)*done+Fraction(early*d*a, a-d)
        return P, a*odd

    def price(self, x0, y0, x1, y1, *, single=False):
        """Optimal price on a box with exclusive upper ends, in raw units."""
        if any(type(z) is not int for z in (x0, y0, x1, y1)):
            raise ValueError("integer coordinates required")
        if self.transpose:
            x0, y0, x1, y1 = y0, x0, y1, x1
        if not (0 <= x0 <= x1 <= self.width and 0 <= y0 <= y1 <= self.height):
            raise ValueError("box outside the pallet")
        x, y, X, Y = map(self._prefix, (x0, y0, x1, y1))
        if single:
            def F(z):
                return _score(z, self.q, self.d)
            return Fraction((F(X)-F(x))*(F(Y)-F(y)), self.q*(self.q+1))
        c, e = self._axis_factors(x)
        C, E = self._axis_factors(X)
        p, h = self._height_factors(y)
        P, H = self._height_factors(Y)
        return Fraction((C-c)*(P-p)+(E-e)*(H-h), self.a**2)


def recognize(A, B, x, y, n):
    """Recover parameters for the odd-layer theorem and its wall transfers."""
    if any(type(z) is not int or z <= 0 for z in (A, B, x, y, n)):
        raise ValueError("five positive integers required")
    g = gcd(x, y)
    a, b = sorted((x//g, y//g))
    u = b-a
    if not u:
        return None
    q = (a-1)//u
    delta = a-q*u
    w, h = max(A, B), min(A, B)
    W, H = w//g, h//g
    f, top = divmod(H-b, a)
    if not (3 <= f <= q and f % 2 and top < u):
        return None
    t, rem = divmod(W, q*b)
    d, slack = divmod(rem, delta)
    r = (f+1)//2
    ell = t-r*d
    if not 1 <= ell <= d:
        return None
    K = r-2 if ell == 1 else r-1
    gamma = u-d*delta
    if gamma < 0 or slack+K*gamma >= delta:
        return None
    return Plan(f, q, d, ell, u, delta, g, w, h, A < B)


def verify(A, B, x, y, n, plan):
    """Check the family and both attaining totals. Plan proves capacity."""
    if type(plan) is not Plan or len(plan) != 10 or type(plan.transpose) is not bool:
        return False
    if any(type(v) is not int for v in plan[:-1]):
        return False
    if plan != recognize(A, B, x, y, n):
        return False
    q, r, t, d, ell = plan.q, plan.r, plan.t, plan.d, plan.ell
    p, a, b = q+1, plan.a, plan.b
    W, H = q*t*b+d, plan.f*a+b
    if (plan._prefix(plan.width), plan._prefix(plan.height)) != (W,H):
        return False
    short = r*a*p*d+q*ell*b
    long = r*a*q*(t-d)-q*ell*a
    one, row, frac, whole = plan.values
    row_bound = q*t*(plan.f+1)+Fraction(q*t*b+r*d, p*a)
    return (short == p*t*a-ell and long == (r-1)*q*t*a and
            plan.occurrences == r*(r-1)*(short+2*long+a*q*t) and
            plan.occurrences == plan.denominator*frac and
            plan.price(0, 0, A, B) == frac and row_bound == row and
            plan.price(0, 0, A, B, single=True) == one and
            whole < frac < row < one)


def decide(A, B, x, y, n):
    """True, False, or None outside the family."""
    plan = recognize(A, B, x, y, n)
    if plan is None:
        return None
    if not verify(A, B, x, y, n, plan):
        raise ArithmeticError("odd-layer identities failed")
    return n <= plan.target-1


def encode(A, B, x, y, n, plan):
    """Six padded unsigned fields. Remaining data follow from the input."""
    if not verify(A, B, x, y, n, plan):
        raise ValueError("unverified plan")
    width = max(A, B, x, y, n).bit_length()
    return ''.join(format(z, f'0{width}b') for z in plan[:6])


def read(A, B, x, y, n, bits):
    """Return the verified plan or None. No strip or tile expansion."""
    plan = recognize(A, B, x, y, n)
    width = max(A, B, x, y, n).bit_length()
    if type(bits) is not str or len(bits) != 6*width or plan is None:
        return None
    return plan if bits == encode(A, B, x, y, n, plan) else None


if __name__ == '__main__':
    for data in ((137,30,7,9), (617,134,31,41), (141,37,6,7),
                 (74,283,14,12), (954,92,15,17), (1806,241,38,45)):
        p = recognize(*data, 1)
        if p is None:
            print(data, "unmatched")
            continue
        if not verify(*data, p.target, p):
            raise ArithmeticError("example check failed")
        print(data, 'optima', *(str(z) for z in p.values))
