"""Four exact optima on the strip family in Section 12 of Packet rounds.

Use recognize(A,B,x,y,n) on the original five positive binary integers.
The return value is a Plan or None for an unmatched input. Plan.whole(i)
and Plan.occurrence(i) use zero-based indices and original physical units.
An occurrence has weight 1/plan.denominator. Its list may contain the same
tile several times. Both prices use boxes with exclusive upper endpoints.
The checker and each lookup use a bounded number of arithmetic operations,
besides the gcd and operations on binary representations.
"""

from fractions import Fraction
from math import gcd
from typing import NamedTuple


def _coordinate(z, v, w):
    """Largest target sum for a fitting source sum, on either wall.

    Source tile lengths are 3v+1 and 4v+1. The targets are 3w+1 and
    4w+1, or the scores 3 and 4 if w is None.
    """
    a, b = 3*v+1, 4*v+1
    best = 0
    for r in range(4):
        if r*a <= z:
            k, rem = divmod(z-r*a, b)
            if w is None:
                value = 3*r + 4*k
            else:
                value = r*(3*w+1) + k*(4*w+1) + min(k//3, rem)
            best = max(best, value)
    return best


def _rotation(d, ell, j):
    """The three runs in a cyclic block of ell horizontal packets."""
    if j+ell <= d:
        return ((False, 4*j), (True, 3*ell), (False, 4*(d-j-ell)))
    return ((True, 3*(j+ell-d)), (False, 4*(d-ell)), (True, 3*(d-j)))


class Plan(NamedTuple):
    d: int
    ell: int
    u: int
    scale: int
    width: int
    height: int
    transpose: bool

    @property
    def t(self):
        return 2*self.d+self.ell

    @property
    def denominator(self):
        return 2*(3*self.d+1)

    @property
    def occurrences(self):
        return self.denominator*13*self.t - 2*self.ell

    @property
    def values(self):
        """One product, row relaxation, placement relaxation, whole tiles."""
        N = 13*self.t
        loss = Fraction(self.ell, 3*self.d+1)
        return N, N-loss/4, N-loss, N-1

    def _physical(self, x, y, w, h):
        g = self.scale
        if self.transpose:
            return g*y, g*x, g*h, g*w
        return g*x, g*y, g*w, g*h

    def whole(self, i):
        """The two-grid packing of the whole-tile optimum."""
        t, a, b = self.t, 3*self.u+1, 4*self.u+1
        if type(i) is not int or not 0 <= i < 13*t-1:
            raise IndexError("whole tile index outside packing")
        if i < 9*t:
            row, col = divmod(i, 3*t)
            return self._physical(col*b, row*a, b, a)
        return self._physical((i-9*t)*a, 3*a, a, b)

    def _seed_occurrence(self, i):
        """An occurrence in the u=d layout. True denotes width b."""
        d, ell = self.d, self.ell
        a, b = 3*d+1, 4*d+1
        ordinary = 2*a-3*ell
        size = 12*(d+ell)+8*d
        special_size = 4*(3*ell-1)+2*(8*d+1)
        if i < ordinary*size:
            j, index = divmod(i, size)
            if j == 0:
                runs = ((True, 3*(d+ell)), (False, 4*d))
            elif j <= a-3*ell:
                runs = ((False, 4*d), (True, 3*(d+ell)))
            else:
                r = (j-1-(a-3*ell))//3
                runs = ((True, 3*d), (False, 4*ell)) + _rotation(d, ell, r)
        else:
            i -= ordinary*size
            if i >= 3*ell*special_size:
                j, entry = divmod(i-3*ell*special_size, 6*self.t)
                k, y = divmod(entry, 2)
                gap = 3*d+j+1 if j < 3*ell-1 else 3*self.t
                return b*k + (d if k >= gap else 0), (b, 2*a)[y], True
            j, index = divmod(i, special_size)
            runs = ((False, 4*d), (True, j), (False, 1),
                    (True, 3*ell-1-j), (False, 4*d))
        x = 0
        for horizontal, length in runs:
            w = b if horizontal else a
            starts = (0, a, a+b, 2*a+b) if horizontal else (0, 3*a)
            if index < length*len(starts):
                k, r = divmod(index, len(starts))
                return x+w*k, starts[r], horizontal
            x += w*length
            index -= length*len(starts)
        raise ArithmeticError("inconsistent strip size")

    def occurrence(self, i):
        """A weighted tile occurrence in physical units, without expansion."""
        if type(i) is not int or not 0 <= i < self.occurrences:
            raise IndexError("fractional occurrence index outside packing")
        x, y, horizontal = self._seed_occurrence(i)
        if self.u != self.d:
            x = _coordinate(x, self.d, self.u)
            y = _coordinate(y, self.d, self.u)
        a, b = 3*self.u+1, 4*self.u+1
        return self._physical(x, y, b, a) if horizontal else self._physical(x, y, a, b)

    def _columns(self, x):
        a, b = 3*self.d+1, 4*self.d+1
        z = _coordinate(x//self.scale, self.u, self.d)
        k, r = divmod(z, b)
        first = a*k + max(0, r-self.d)
        return first, z-first

    def _rows(self, y):
        a, b = 3*self.d+1, 4*self.d+1
        H = 3*a+b
        z = _coordinate(y//self.scale, self.u, self.d)
        P = Q = 0
        # Twice the two row factors, including both entries at a coincidence.
        for i, p, q in ((a-1, 2*a, 0), (b-1, 0, 2*a),
                        (2*a-1, 2*(a-self.d), 0), (2*a, self.d, 0)):
            copies = int(i < z) + int(H-1-i < z)
            P += copies*p
            Q += copies*q
        return P, Q

    def price(self, x0, y0, x1, y1, *, single=False):
        """Optimal two-product cost of a box, or best single-product cost."""
        if any(type(t) is not int for t in (x0, y0, x1, y1)):
            raise ValueError("integer endpoints required")
        if self.transpose:
            x0, y0, x1, y1 = y0, x0, y1, x1
        if not (0 <= x0 <= x1 <= self.width and 0 <= y0 <= y1 <= self.height):
            raise ValueError("box outside the pallet")
        if single:
            def value(z):
                return _coordinate(z//self.scale, self.u, None)
            return Fraction((value(x1)-value(x0))*(value(y1)-value(y0)), 12)
        C, D = self._columns(x0)
        E, F = self._columns(x1)
        P, Q = self._rows(y0)
        R, S = self._rows(y1)
        return Fraction((E-C)*(R-P)+(F-D)*(S-Q), 2*(3*self.d+1)**2)


def recognize(A, B, x, y, n):
    """Recognize exactly this family, including height slack and common scale."""
    if any(type(v) is not int or v <= 0 for v in (A, B, x, y, n)):
        raise ValueError("five positive integers required")
    scale = gcd(x, y)
    a, b = sorted((x//scale, y//scale))
    u = b-a
    if u < 1 or a != 3*u+1:
        return None
    h, w = sorted((A, B))
    W, H = w//scale, h//scale
    t, d = divmod(W, 3*b)
    ell = t-2*d
    if not (1 <= ell <= d <= u and (u == d or ell == 1)):
        return None
    if not 0 <= H-(3*a+b) < u:
        return None
    return Plan(d, ell, u, scale, w, h, A < B)


def verify(A, B, x, y, n, plan):
    """Check the exact values on the original input by the strip identities."""
    if type(plan) is not Plan or len(plan) != 7 or type(plan.transpose) is not bool:
        return False
    if any(type(v) is not int for v in plan[:6]):
        return False
    if plan != recognize(A, B, x, y, n):
        return False
    d, ell, t = plan.d, plan.ell, plan.t
    a = 3*d+1
    ordinary = 2*a-3*ell
    b_slots = ordinary*3*(d+ell) + 3*ell*(3*ell-1)
    a_slots = ordinary*4*d + 3*ell*(8*d+1)
    one, row, frac, whole = plan.values
    return (b_slots == 3*t*a and a_slots == 4*t*a-ell and
            plan.occurrences == 4*b_slots + 2*a_slots + 2*a*3*t and
            plan.occurrences == plan.denominator*frac and
            plan.price(0, 0, A, B) == frac and
            plan.price(0, 0, A, B, single=True) == one and
            whole < frac < row < one)


def decide(A, B, x, y, n):
    """True, False, or None outside the family."""
    plan = recognize(A, B, x, y, n)
    if plan is None:
        return None
    if not verify(A, B, x, y, n, plan):
        raise ArithmeticError("strip certificate failed")
    return n <= plan.values[-1]


def encode(A, B, x, y, n, plan):
    """Three unsigned fields. Remaining parameters follow from the input."""
    if not verify(A, B, x, y, n, plan):
        raise ValueError("unverified layout")
    width = max(A, B, x, y, n).bit_length()
    return ''.join(format(i, f'0{width}b') for i in plan[:3])


def read(A, B, x, y, n, bits):
    """Check the binary representation, without unpacking strips or tiles."""
    plan = recognize(A, B, x, y, n)
    width = max(A, B, x, y, n).bit_length()
    if type(bits) is not str or len(bits) != 3*width or plan is None:
        return None
    return plan if bits == encode(A, B, x, y, n, plan) else None
