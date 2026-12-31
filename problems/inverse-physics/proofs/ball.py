"""Integer-interval proof for a single plane wave and a reference ball, kR=5.

Run python3 -B proofs/ball.py. Standard library only. No input tables.
All proof comparisons are exact integer or rational operations. Numbers
converted to float solely for printing have no logical role.
"""

import json
from fractions import Fraction as F
from math import comb, factorial

if not __debug__:
    raise RuntimeError("Proof assertions are required. Run Python without optimization.")

D = 10**60
N = 20


def ceildiv(a, b):
    return -((-a) // b)


class I:
    """Closed interval with endpoints integer multiples of 1/D."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert lo <= hi and type(lo) is int and type(hi) is int
        self.lo, self.hi = lo, hi

    def __add__(self, other):
        other = i(other)
        return I(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-i(other))

    def __rsub__(self, other):
        return (-self) + other

    def __mul__(self, other):
        other = i(other)
        r = (self.lo * other.lo, self.lo * other.hi, self.hi * other.lo, self.hi * other.hi)
        return I(min(r) // D, ceildiv(max(r), D))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = i(other)
        assert other.lo > 0
        return self * I(D * D // other.hi, ceildiv(D * D, other.lo))

    def mag(self):
        return max(abs(self.lo), abs(self.hi))


def i(a):
    if isinstance(a, I):
        return a
    if type(a) is int:
        return I(a * D, a * D)
    assert isinstance(a, F)
    return I(a.numerator * D // a.denominator, ceildiv(a.numerator * D, a.denominator))


def enc(partial, error):
    assert error >= 0
    return I(i(partial - error).lo, i(partial + error).hi)


def initial():
    """H_0(5), H_1(5) and their spherical analogues by rational series."""

    def atan(u):
        return enc(sum((-1) ** j * u ** (2 * j + 1) / (2 * j + 1) for j in range(60)), u**121 / 121)

    def log_series(u):
        # log((1+u)/(1-u))
        return enc(
            2 * sum(u ** (2 * j + 1) / (2 * j + 1) for j in range(105)),
            2 * u**211 / (211 * (1 - u * u)),
        )

    pi = 16 * atan(F(1, 5)) - 4 * atan(F(1, 239))
    # Euler-Maclaurin for H_256, including B_36. Remainder bounded by B_38.
    bern = [F(1)]
    for n in range(1, 39):
        bern.append(-sum(comb(n + 1, k) * bern[k] for k in range(n)) / (n + 1))
    base = sum(F(1, j) for j in range(1, 257)) - F(1, 512)
    corr = sum(bern[j] / (j * 256**j) for j in range(2, 37, 2))
    gamma = enc(base + corr, abs(bern[38]) / (38 * 256**38)) - 8 * log_series(F(1, 3))
    L = gamma + log_series(F(3, 7))
    # sum for J0, derivative, harmonic-number term and its derivative
    h = term = F(0)
    vals = [F(0)] * 4
    for n in range(65):
        if n:
            h += F(1, n)
        term = F(-25, 4) ** n / factorial(n) ** 2
        for j, k in enumerate([1, F(2 * n, 5), h, h * F(2 * n, 5)]):
            vals[j] += term * k
    # For n>=65 all four term magnitudes are bounded by n^2 |term_n|,
    # with successive ratio <=25/(4*65^2)<1/2.
    e = 2 * 65**2 * F(25, 4) ** 65 / factorial(65) ** 2
    j0, dj0, y, dy = [enc(v, e) for v in vals]
    y0 = 2 * (L * j0 - y) / pi
    y1 = -2 * (j0 / 5 + L * dj0 - dy) / pi
    sin = enc(
        sum(F((-1) ** n * 5 ** (2 * n + 1), factorial(2 * n + 1)) for n in range(60)),
        F(5**121, factorial(121)),
    )
    cos = enc(
        sum(F((-1) ** n * 5 ** (2 * n), factorial(2 * n)) for n in range(60)),
        F(5**120, factorial(120)),
    )
    return pi, {
        2: [(j0, y0), (-dj0, y1)],
        3: [(sin / 5, -cos / 5), (sin / 25 - cos / 5, -cos / 25 - sin / 5)],
    }


class Poly:
    """Interval power coefficients, ascending order."""

    def __init__(self, p):
        self.p = tuple(i(x) for x in p)

    def __neg__(self):
        return Poly([-x for x in self.p])

    def __add__(self, other):
        if not isinstance(other, Poly):
            other = Poly([other])
        diff = len(self.p) - len(other.p)
        a, b = self.p + (i(0),) * max(0, -diff), other.p + (i(0),) * max(0, diff)
        return Poly([x + y for x, y in zip(a, b)])

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-other)

    def __mul__(self, other):
        if not isinstance(other, Poly):
            return Poly([x * other for x in self.p])
        a = [i(0)] * (len(self.p) + len(other.p) - 1)
        for j, v in enumerate(self.p):
            for k, w in enumerate(other.p):
                a[j + k] = a[j + k] + v * w
        return Poly(a)

    __rmul__ = __mul__

    def diff(self):
        return Poly([v * j for j, v in enumerate(self.p) if j] or [0])

    def bernstein(self):
        n = len(self.p) - 1
        return [
            sum(self.p[j] * F(comb(k, j), comb(n, j)) for j in range(k + 1)) for k in range(n + 1)
        ]


def split(values):
    l, r = [values[0]], [values[-1]]
    while len(values) > 1:
        values = [
            I((a.lo + b.lo) // 2, ceildiv(a.hi + b.hi, 2)) for a, b in zip(values, values[1:])
        ]
        l.append(values[0])
        r.append(values[-1])
    return l, r[::-1]


def lower(poly, target, depth=18):
    # A polynomial lies in the convex hull of its Bernstein coefficients.
    def verify(b, n):
        lo = min(x.lo for x in b)
        if lo > target:
            return lo, 1
        if not n:
            raise ArithmeticError(("lower bound failed", lo / D, target / D))
        (u, j), (v, k) = (verify(a, n - 1) for a in split(b))
        return min(u, v), j + k

    return verify(poly.bernstein(), depth)


def sup(poly, depth=3):
    def verify(b, n):
        if not n:
            return max(x.mag() for x in b)
        return max(verify(a, n - 1) for a in split(b))

    return i(F(verify(poly.bernstein(), depth), D))


def moment(alpha, j, n):
    # E[X^j(1+X)^(-alpha)] where X=(u s/10)^2 with density 2 K0(s)/pi.
    # Taylor with n terms. Use a uniform absolute remainder on 0<=u<=1.
    b = F(1)
    coeff = []
    for k in range(n + 1):
        m = k + j
        v = b * F(factorial(2 * m), 2**m * factorial(m)) ** 2 / 100**m
        if k < n:
            coeff += [0] * (2 * m - len(coeff)) + [v]
        b *= -(alpha + k) / (k + 1)
    return Poly(coeff), i(abs(v))


def rotating(x, y, k):
    return ((x, y), (-y, x), (-x, -y), (y, -x))[k % 4]


def check(d, pi, hs):
    hs = hs.copy()
    for n in range(1, N):
        hs.append(tuple(x * F(2 * n + d - 2, 5) - y for x, y in zip(hs[n], hs[n - 1])))

    def sq(k):
        x, y = hs[k]
        return x * x + y * y

    assert sq(1).hi < 4 * sq(0).lo and sq(N).lo > 10**16 * D and sq(N - 1).hi < sq(N).lo
    one, zero, u = Poly([1]), Poly([0]), Poly([0, 1])
    # h_n(r)=f_n(u)h_0(r)+g_n(u)h_1(r), u=5/r.
    basis = [(one, zero), (zero, one)]
    ang = u * 2 - 1  # cos(theta)=2u-1 in independent boundary test
    polys = [one, ang]
    for n in range(1, N):
        basis.append(tuple(u * F(2 * n + d - 2, 5) * a - b for a, b in zip(basis[n], basis[n - 1])))
        alpha = F(2) if d == 2 else F(2 * n + 1, n + 1)
        polys.append(ang * polys[n] * alpha - polys[n - 1] * (alpha - 1))
    pr, pm, qr, qm, vr, vm = [zero] * 6
    for n, (j, y) in enumerate(hs):
        weight = (1 if n == 0 else 2) if d == 2 else 2 * n + 1
        x0, y0 = weight * j / sq(n), -weight * y / sq(n)
        x1, y1 = rotating(x0, y0, n)
        vr, vm = vr + polys[n] * x1, vm + polys[n] * y1
        x2, y2 = rotating(x0 * j, y0 * j, -n)
        f, g = basis[n]
        pr, pm, qr, qm = pr + f * x2, pm + f * y2, qr + g * x2, qm + g * y2
    boundary, leaves = lower(vr * vr + vm * vm, D // 100)
    if d == 2:
        for x, sign in [(F(1), -1), (F(4, 5), 1), (F(1, 2), -1), (F(0), 1)]:
            v = i(0)
            for coeff in reversed(vr.p):
                v = v * ((1 + x) / 2) + coeff
            assert (v * sign).lo > D // 100 + D // 10**6
    A, B = pr * pr + pm * pm, qr * qr + qm * qm
    Z, W = pr * qr + pm * qm, pm * qr - pr * qm
    if d == 3:
        T = A + B * (one + u * u * F(1, 25)) + Z * u * F(2, 5) - W * 2
        poly = (T * 2 + u * T.diff()) * F(1, 25)
        err = i(0)
    else:
        # With these polynomials |s_N|^2 = (2/(5*pi)) u
        # times (A+B) M_{1/2,0}+2B M_{1/2,1}+(u/5) Z M_{3/2,0}-2W.
        poly = (W + W.diff() * u) * (-2)
        err = i(0)
        for coeff, twice, j, nterms in [
            ((A + B).diff() * u, 1, 0, 5),
            (B.diff() * u * 2, 1, 1, 4),
            (A + B + Z.diff() * u * u * F(1, 5), 3, 0, 5),
            (B * 6, 3, 1, 4),
            (B * 4, 3, 2, 3),
            (Z * u * F(2, 5), 5, 0, 5),
            (Z * u * F(-1, 5), 5, 1, 4),
        ]:
            approximation, error = moment(F(twice, 2), j, nterms)
            poly = poly + coeff * approximation
            err = err + sup(coeff) * error
        poly = poly * (i(2) / (pi * 5))
        err = err * 2 / (pi * 5)
    axis, parts = lower(poly, D // 4 + err.hi)
    return {
        "dimension": d,
        "normal_partial_sum_squared_lower": boundary / D,
        "normal_subintervals": leaves,
        "axis_polynomial_lower": axis / D,
        "axis_subintervals": parts,
        "axis_remainder_upper": err.hi / D,
        "scaled_derivative_lower": (axis - err.hi) / D,
    }


def verify():
    if not __debug__:
        raise RuntimeError("run without -O; all proof assertions must be enabled")
    pi, data = initial()
    # Alternating lower bound for 8 J_2(x)/x^2 on x in [0,5], variable x^2/25.
    j2 = Poly([2 * F(-25, 4) ** j / (factorial(j) * factorial(j + 2)) for j in range(12)])
    lo, _ = lower(j2, 0)
    # Tail from n>=21. The successive ratio for each majorant is <1/2.
    scale = F(5, 2) ** 21 / factorial(21)
    e, de = 2 * 43 * scale, 2 * 43 * 14 * scale
    assert e < F(1, 10**9) and de < F(1, 10**8)
    assert 2 * (7000 * e + 441 * de + e * de) < F(1, 10000)
    assert (1 + e) ** 2 - F(1, 4) * F(3, 8) < (1 - e) ** 2
    return {
        "order": N,
        "scale_digits": 60,
        "normalized_J2_lower": lo / D,
        "bounds": [check(d, pi, data[d]) for d in (2, 3)],
    }


if __name__ == "__main__":
    print(json.dumps(verify(), indent=2))
