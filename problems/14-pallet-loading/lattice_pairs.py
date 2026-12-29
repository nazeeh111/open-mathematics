"""A stable replacement of a small equal-area pair using ten common boxes.

Each source has a positive input rectangle and ten boxes of side 30000D.
We cut independently, retaining absolute coordinates in the component boxes.
An emitted pair is either identical or carries a cyclic.Array certificate.
The placement proof permits a local rectangle larger than the period.
"""
from dataclasses import dataclass
from math import gcd, isqrt

from cyclic import Array, verify_array
from thin import floor_sum
from paired import _List
from equal_area import area, match, require


def _short(a, b, D):
    """A small primitive pair d,z with d + eps*b*z equal to zero mod a."""
    q = isqrt(D)
    h = a // (q + 1)
    slope = pow(b, -1, a)

    def seen(up_to):
        def less_than(bound):
            return (floor_sum(up_to, a, slope, slope)
                    - floor_sum(up_to, a, slope, slope - bound))
        return less_than(h + 1) > 0 or less_than(a - h) < up_to

    lo, hi = 1, q
    while lo < hi:
        mid = (lo + hi)//2
        if seen(mid):
            hi = mid
        else:
            lo = mid + 1
    d = lo
    t = (d * slope) % a
    z, eps = (t, -1) if t <= h else (a - t, 1)
    require(1 <= z <= h and (d + eps*b*z) % a == 0, "short lattice point")
    r = (d + eps*b*z) // a
    g = gcd(r, z)
    return d // g, z // g, eps


@dataclass(frozen=True)
class Basis:
    a: int
    b: int
    D: int
    eps: int
    d: tuple
    z: tuple
    L: tuple

    @property
    def det(self):
        return self.d[0]*self.z[1] - self.d[1]*self.z[0]

    @property
    def N(self):
        return tuple(self.b * z + (d if self.eps > 0 else 0)
                     for d, z in zip(self.d, self.z))

    def lift(self, t):
        require(1 <= t <= self.D, "source outside cap")
        z = -self.eps * t * pow(self.b, -1, self.a) % self.a
        first = (t*self.z[1] - z*self.d[1]) // self.det
        last = (z*self.d[0] - t*self.z[0]) // self.det
        result = (first, last)
        require(first*self.d[0] + last*self.d[1] == t, "bad physical lift")
        require(first*self.z[0] + last*self.z[1] == z, "bad second coordinate")
        require(all(abs(v) <= 6*l for v, l in zip(result, self.L)), "coefficient limit")
        return result

    def null_terms(self, P):
        d, e = self.d
        n = (e, -d)
        c = (P[0][0]*d + P[0][1]*e) // e
        u = c * pow(d, -1, e) % e
        q = [u, (c - u*d)//e]
        h = int(abs(n[0])*self.L[1] < abs(n[1])*self.L[0])
        require(6*abs(n[h]) >= self.L[h], "pivot")
        k = (2*q[h]+n[h])//(2*n[h])
        q = tuple(q[i] - k*n[i] for i in (0, 1))
        s = tuple((P[i][h] - n[i]*q[h])//n[h] for i in (0, 1))
        require(all(abs(x) <= 459*l for x, l in zip(s, self.L)), "row coefficient")
        require(all(abs(x) <= 8694*l for x, l in zip(q, self.L)), "column coefficient")
        for i in (0, 1):
            for j in (0, 1):
                require(P[i][j] == n[i]*q[j] + s[i]*n[j], "null identity")
        return q, s

    def array(self, i, j, first, second):
        if self.eps < 0:
            first, second = second, first
        g, h = gcd(first.w, second.w), gcd(first.h, second.h)
        A, B = self.N[i], self.N[j]
        z = Array(first.w//g, second.w//g, g*A, g*(A-self.d[i]),
                  h*B, h*(B-self.d[j]))
        m, n = (self.a, self.b) if self.eps == 1 else (self.b, self.a)
        require(verify_array(z.width, z.height, m, n, z.area_covered//(m*n), z),
                "local array verification")
        require(z.waste == area(first.actual) == area(second.actual), "incorrect array loss")
        require(max(z.width, z.height) <= 110000*m*n, "array space")
        require((z.width + first.actual.w) % m == (z.height + first.actual.h) % m == 0,
                "negative congruences")
        require((z.width - second.actual.w) % n == (z.height - second.actual.h) % n == 0,
                "positive congruences")
        return z


def basis(a, b, D):
    if not (2 <= a < b and gcd(a, b) == 1 and 1 <= D and 30000*D <= a):
        raise ValueError("expected coprime 2 <= a < b and 30000D <= a")
    d, z, eps = _short(a, b, D)
    r = (d + eps*b*z) // a
    L2 = max(d, (D*z + a - 1)//a)
    L1 = (D + L2 - 1)//L2
    if a*d >= D*z:
        zp = pow(r, -1, z)
        rp = (r*zp - 1)//z
        dp = a*rp - eps*b*zp
        k = (dp - 1)//d
        dp, zp = dp - k*d, zp - k*z
    else:
        zp = (-pow(r, -1, z)-1) % z + 1
        rp = (r*zp + 1)//z
        dp = a*rp - eps*b*zp
    t = Basis(a, b, D, eps, (d, dp), (z, zp), (L1, L2))
    require(abs(t.det) == a and gcd(*t.d) == 1 and L1*L2 >= D, "basis determinant")
    for x, y, L in zip(t.d, t.z, t.L):
        require(1 <= x and x*L <= 3*D and 1 <= y and y*L <= 3*a, "basis size")
        require((x+eps*b*y) % a == 0, "basis congruence")
    return t


@dataclass(frozen=True)
class Coefficient:
    actual: object
    w: int
    h: int


class ScaledCuts:
    """Translate a coefficient cut into the two physical units of one cell."""
    def __init__(self, owner, d, e):
        self.owner = owner
        self.d = d
        self.e = e

    def view(self, rect):
        if rect is None:
            return None
        require(rect.w % self.d == rect.h % self.e == 0, "nonintegral coefficient")
        return Coefficient(rect, rect.w // self.d, rect.h // self.e)

    def right(self, p, k):
        return tuple(map(self.view, self.owner.right(p.actual, k*self.d)))

    def top(self, p, k):
        return tuple(map(self.view, self.owner.top(p.actual, k*self.e)))


class StablePair:
    """A finite description of all matched pieces inside the eleven input boxes."""
    def __init__(self, b0, left, right):
        self.base = b0
        self.pairs = []
        self.cells = {(i, j): [[], []] for i in (0, 1) for j in (0, 1)}
        self.next_box = 1
        require(left[0]*left[1] == right[0]*right[1] > 0, "unequal input")
        side = 30000*b0.D
        self.ledgers = tuple(_List([shape] + [(side, side)]*10, ()) for shape in (left, right))
        A, B = self.expand(0), self.expand(1)
        P = [[A[0][i]*A[1][j] - B[0][i]*B[1][j] for j in (0, 1)] for i in (0, 1)]
        q, s = b0.null_terms(P)
        d, e = b0.d
        for j, value in enumerate(q):
            if value:
                copies = self.blank(d*e, abs(value)*b0.d[j])
                for i in (0, 1):
                    sign = i ^ int(value > 0)
                    self.cells[i, j][sign].append(copies[sign])
        for i, value in enumerate(s):
            if value:
                copies = self.blank(abs(value)*b0.d[i], d*e)
                for j in (0, 1):
                    sign = j ^ int(value > 0)
                    self.cells[i, j][sign].append(copies[sign])
        for k in range(self.next_box, 11):
            self.emit(*(owner.original[k] for owner in self.ledgers))
        for i in (0, 1):
            for j in (0, 1):
                lefts, rights = self.cells[i, j]
                if not lefts and not rights:
                    continue
                require(lefts and rights and len(lefts)+len(rights) <= 4, "cell sizes")
                a, b = [ScaledCuts(owner, b0.d[i], b0.d[j]) for owner in self.ledgers]
                for u, v in match(a, b, [a.view(t) for t in lefts], [b.view(t) for t in rights]):
                    self.emit(u.actual, v.actual, b0.array(i, j, u, v))
        require(not any(o.items for o in self.ledgers), "unmatched regions")
        require(len(self.pairs) <= 3000, "replacement size")

    def emit(self, left, right, array=None):
        if left is None and right is None:
            return
        require(area(left) == area(right) > 0, "different areas")
        if array is None:
            require((left.w, left.h) == (right.w, right.h), "direct shape mismatch")
        self.ledgers[0].pop(left)
        self.ledgers[1].pop(right)
        self.pairs.append((left, right, array))

    def blank(self, w, h):
        k = self.next_box
        self.next_box += 1
        require(1 <= k <= 10 and max(w, h) <= 30000*self.base.D, "filler size")
        u, v = self.ledgers
        a, b = u.right(u.original[k], w)
        c, d = v.right(v.original[k], w)
        self.emit(a, c)
        a, b = u.top(b, h)
        c, d = v.top(d, h)
        self.emit(a, c)
        return b, d

    def split(self, rect, sign, coeff, vertical):
        sizes = [v*d for v, d in zip(coeff, self.base.d)]
        require(sum(sizes) == (rect.h if vertical else rect.w), "split length")
        if not all(sizes):
            yield int(sizes[0] == 0), sign, rect
            return
        if min(sizes) > 0:
            owner = self.ledgers[sign]
            first, second = (owner.top if vertical else owner.right)(rect, sizes[1])
            yield 0, sign, first
            yield 1, sign, second
            return
        j = int(sizes[0] < 0)
        copies = self.blank(rect.w, sizes[j]) if vertical else self.blank(sizes[j], rect.h)
        owner = self.ledgers[1-sign]
        extra, old = (owner.top if vertical else owner.right)(
            copies[1-sign], rect.h if vertical else rect.w)
        if sign == 0:
            self.emit(rect, old)
        else:
            self.emit(old, rect)
        yield j, sign, copies[sign]
        yield 1-j, 1-sign, extra

    def expand(self, side):
        orig = self.ledgers[side].original[0]
        r, s = self.base.lift(orig.w), self.base.lift(orig.h)
        for i, sign, p in self.split(orig, side, r, False):
            for j, final, q in self.split(p, sign, s, True):
                self.cells[i, j][final].append(q)
        return r, s
