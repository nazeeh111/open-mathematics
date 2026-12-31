"""Integer interval checker for a single-wave disk and sphere size interval.

This file only uses the standard library.  Every implication uses integers
or fractions.  See paper/equator.tex for the analytic estimates.  Run from
the root with python3 -B proofs/equator.py.  No downloaded tables.
"""

import json
from fractions import Fraction as F
from functools import lru_cache
from math import comb, factorial, isqrt

if not __debug__:
    raise RuntimeError("Proof assertions are required. Run Python without optimization.")

P = 10**230
Q = 10**130
STEP = 1024
N = 36
ORDERS = tuple(range(0, N + 1, 2))
BAND = STEP // 4
LIM = 16
FAR = 128
TOL = Q * Q // 10**6


def up(a, b):
    return -((-a) // b)


class I:
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        assert type(a) is int and type(b) is int and a <= b
        self.a, self.b = a, b

    @classmethod
    def rational(cls, a, b=1):
        return I((P * a) // b, up(P * a, b))

    def __add__(self, o):
        return I(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return I(self.a - o.b, self.b - o.a)

    def __neg__(self):
        return I(-self.b, -self.a)

    def __mul__(self, o):
        vals = self.a * o.a, self.a * o.b, self.b * o.a, self.b * o.b
        return I(min(vals) // P, up(max(vals), P))

    def scale(self, a, b=1):
        assert b > 0
        if a < 0:
            return -self.scale(-a, b)
        return I((self.a * a) // b, up(self.b * a, b))

    def __truediv__(self, o):
        assert o.a > 0
        return I(
            (P * self.a) // (o.b if self.a >= 0 else o.a),
            up(P * self.b, (o.a if self.b >= 0 else o.b)),
        )

    def mag(self):
        return max(abs(self.a), abs(self.b))

    def lower(self):
        return max(0, self.a, -self.b)

    def trim(self):
        return self.a // (P // Q), up(self.b, P // Q)


ZERO = I(0, 0)
ONE = I(P, P)
TINY = I(-P // 10**150, P // 10**150)


def ration(f):
    return I.rational(f.numerator, f.denominator)


def constants():
    def at(n):
        total = sum(F((-1) ** j, (2 * j + 1) * n ** (2 * j + 1)) for j in range(125))
        return ration(total) + TINY

    pi = at(5).scale(16) - at(239).scale(4)
    # H_256 expansion, with remainder bounded by the B_38 term.
    b = [F(1)]
    for n in range(1, 39):
        b.append(-sum(comb(n + 1, j) * b[j] for j in range(n)) / F(n + 1))
    base = sum(F(1, j) for j in range(1, 257)) - F(1, 512)
    val = base + sum(b[j] / (j * 256**j) for j in range(2, 37, 2))
    rem = abs(b[38]) / (38 * 256**38)
    gamma = ration(val) + I(-P, P) * ration(rem) - logunit(1, 3).scale(8)
    return pi, gamma


def logunit(n, d):
    # 2 atanh(n/d) for n/d in [0,1/3]
    assert 0 <= 3 * n <= d
    a = I.rational(n, d)
    t = a * a
    v = ZERO
    for j in range(169):
        v = v + a.scale(2, 2 * j + 1)
        a = a * t
    return v + TINY


LOG2 = logunit(1, 3)
PI, GAMMA = constants()


def loghalf(x):
    m = x.bit_length() - 1
    return LOG2.scale(m - 11) + logunit(x - 2**m, x + 2**m)


@lru_cache(None)
def size(ceiling):
    # All series stop before index j.  Verify the elementary omitted bound.
    j = 200 + 3 * ceiling
    assert 1 <= ceiling <= FAR
    assert 16 * j**2 * ceiling ** (2 * j) * 10**150 < 4**j * factorial(j) ** 2
    assert 2 * ceiling ** (2 * j + 1) * 10**150 < factorial(2 * j)
    return j


@lru_cache(maxsize=1024)
def starts(x):
    assert STEP // 4 <= x <= FAR * STEP
    m = size(up(x, STEP))
    # Series for J_0, its derivative and the two harmonic-number terms.
    f, h = ONE, ZERO
    j, y, dj, dy = ONE, ZERO, ZERO, ZERO
    co, si = ONE, I.rational(x, STEP)
    a, b = co, si
    for i in range(1, m):
        den = (2 * i * STEP) ** 2
        f = f.scale(-x * x, den)
        h = h.scale(-x * x, den) + f.scale(1, i)
        j, y = j + f, y + h
        dj = dj + f.scale(2 * i * STEP, x)
        dy = dy + h.scale(2 * i * STEP, x)
        a = a.scale(-x * x, 2 * i * (2 * i - 1) * STEP**2)
        b = b.scale(-x * x, 2 * i * (2 * i + 1) * STEP**2)
        co, si = co + a, si + b
    j, dj, y, dy, co, si = [t + TINY for t in (j, dj, y, dy, co, si)]
    c = GAMMA + loghalf(x)
    y0 = (c * j - y).scale(2) / PI
    y1 = (j.scale(STEP, x) + c * dj - dy).scale(-2) / PI
    return ((j, y0), (-dj, y1)), (
        (si.scale(STEP, x), co.scale(-STEP, x)),
        ((si.scale(STEP, x) - co).scale(STEP, x), (-co.scale(STEP, x) - si).scale(STEP, x)),
    )


def weight(d, l):
    if d == 2:
        return F(1 if l == 0 else 2)
    return F((2 * l + 1) * comb(l, l // 2), 2**l)


def pcoef(d, l):
    if d == 2:
        return F(1, 2**l * factorial(l))
    return F(2**l * factorial(l), factorial(2 * l + 1))


def leading(d, l):
    if d == 2:
        return I.rational(2**l * factorial(l - 1)) / PI
    return I.rational(factorial(2 * l), 2**l * factorial(l))


def scaleup(f):
    return up(Q * f.numerator, f.denominator)


def downmag(t):
    return max(0, t[0], -t[1])


def uppermag(t):
    return max(abs(t[0]), abs(t[1]))


def ceilroot(x):
    return isqrt(x) + 1


class Proof:
    def __init__(self, d):
        self.d = d
        self.w = [ration(weight(d, l)) for l in ORDERS]
        self.poisson = [pcoef(d, l) for l in ORDERS]
        self.leading = [leading(d, l) if l else None for l in ORDERS]
        self.stats = dict(
            inside=0,
            derivative=0,
            exterior=0,
            far=0,
            radial_sites=0,
            coefficient_sites=0,
            rectangle_tests=0,
        )
        # Counts, and margin lower bounds rounded down to millionths.
        self.minima = {key: 10**12 for key in ("inside", "derivative", "exterior", "far")}
        self.points = lru_cache(maxsize=4096)(self._points)
        self.coeff = lru_cache(maxsize=1024)(self._coeff)
        self.radial = lru_cache(maxsize=4096)(self._radial)
        self.bounds = lru_cache(maxsize=512)(self._bounds)
        self.values = lru_cache(maxsize=32768)(self._values)
        self.near = lru_cache(maxsize=2048)(self._near)

    def record(self, name, margin):
        assert margin > 0
        self.stats[name] += 1
        self.minima[name] = min(self.minima[name], (10**6 * margin) // (Q * Q))

    def _points(self, x):
        a = list(starts(x)[self.d - 2])
        for l in range(1, N + 1):
            a.append(
                tuple(a[l][j].scale((2 * l + self.d - 2) * STEP, x) - a[l - 1][j] for j in (0, 1))
            )
        return a

    def _radial(self, x):
        self.stats["radial_sites"] += 1
        d = self.d
        data = self.points(x)
        out = []
        for l in ORDERS:
            j, y = data[l]
            low = isqrt(j.lower() ** 2 + y.lower() ** 2)
            high = ceilroot(j.mag() ** 2 + y.mag() ** 2)
            # Supremum over all r>=x/STEP by Nicholson and the derivative recurrence.
            first = up((l + d - 2) * STEP * high, x) + high
            if not l:
                first = ceilroot(data[1][0].mag() ** 2 + data[1][1].mag() ** 2)
            second = (
                up((d - 1) * STEP * first, x) + high + up(l * (l + d - 2) * STEP**2 * high, x * x)
            )
            third = (
                up((d - 1) * STEP * second, x)
                + first
                + up((d - 1 + l * (l + d - 2)) * STEP**2 * first, x * x)
                + up(2 * l * (l + d - 2) * STEP**3 * high, x**3)
            )
            dj = j.scale(l * STEP, x) - data[l + 1][0]
            dy = y.scale(l * STEP, x) - data[l + 1][1]
            out.append(
                (
                    j.trim(),
                    (-y).trim(),
                    dj.trim(),
                    (-dy).trim(),
                    *(up(z, P // Q) for z in (high, first, second, third)),
                    low // (P // Q),
                )
            )
        return out

    def _coeff(self, x):
        self.stats["coefficient_sites"] += 1
        data = self.points(x)
        out = []
        for l, w in zip(ORDERS, self.w):
            j, y = data[l]
            t = j * j + y * y
            a, b = w * j * j / t, -(w * j * y) / t
            out.append((a.trim(), b.trim()))
        return out

    def _bounds(self, x, y):
        # x,y refer to the reference radius interval in integer ticks.
        d = self.d
        q = self.radial(y)
        q0 = self.radial(x)
        C = self.coeff(x)
        data = []
        for l, w, poiss, a, b, parts in zip(ORDERS, self.w, self.poisson, q, q0, C):
            h = a[8]
            assert h > 0
            # |beta'| = W(r) / |H_l|^2.  w is included only once.
            W = up(2 * P * STEP * Q, PI.a * x) if d == 2 else up(STEP**2 * Q, x * x)
            u = up(W * Q * Q, h * h)
            ratio = Q + up((l + d - 2) * STEP * Q, x) if l else up(b[5] * Q, h)
            second = up(u * (up((d - 1) * STEP * Q, x) + 2 * ratio) * w.b, P * Q)
            bb = ceilroot(sum(uppermag(t) ** 2 for t in parts))
            poisson_bound = poiss * F(y, STEP) ** l
            upper = min(
                up(w.b * Q, P),
                bb + up((y - x) * u * w.b, STEP * P),
                up(scaleup(poisson_bound) * w.b * Q, P * h),
            )
            data.append((upper, second))
        return data

    def _values(self, x, r, der):
        # Lower and upper corner values for the chosen real partial sum.
        a = self.coeff(x)
        b = self.radial(r)
        z = 0
        for left, right in zip(a, b):
            for (lo, hi), (l, u) in zip(left, right[2 * der : 2 * der + 2]):
                z += max(lo * l, lo * u, hi * l, hi * u)
        return z

    def _near(self, x, y):
        # S>1 below r=y/(4*STEP) by separating high orders.
        d = self.d
        l0 = 2 * up(y, 2 * STEP)
        assert 2 <= l0 <= N and y % 4 == 0
        data = self.points(y)
        if not data[l0][1].b < 0 or not data[l0 + 1][1].b < data[l0][1].a:
            return None
        low = Q * Q
        high = 0
        for l, bd, h, c0, c1, lead in zip(
            ORDERS,
            self.bounds(x, y),
            self.radial(y // 4),
            self.coeff(x),
            self.coeff(y),
            self.leading,
        ):
            if l < l0:
                low += bd[0] * h[4]
            else:
                b = min(c0[1][0], c1[1][0])
                assert b > 0
                v = (lead.a * (4 * STEP) ** (l + d - 2)) // (y ** (l + d - 2) * (P // Q))
                high += b * max(0, v - Q)
        if high <= low:
            return None
        return high - low

    def rectangle(self, x, y, r, s, der):
        assert x < y and r < s
        self.stats["rectangle_tests"] += 1
        bounds = self.bounds(x, y)
        vals = self.radial(r)
        if not der:
            triangle = sum(p[0] * q[4] for p, q in zip(bounds, vals))
            if triangle + TOL < Q * Q:
                self.record("far", Q * Q - triangle - TOL)
                return
        e1 = up(
            (y - x) ** 2 * sum(p[1] * q[4 + der] for p, q in zip(bounds, vals)), 8 * STEP * STEP
        )
        e2 = up(
            (s - r) ** 2 * sum(p[0] * q[6 + der] for p, q in zip(bounds, vals)), 8 * STEP * STEP
        )
        target = (1 - der) * Q * Q - TOL
        if e1 + e2 < 100 * Q * Q or der:
            margin = target - e1 - e2 - max(self.values(i, j, der) for i in (x, y) for j in (r, s))
            if margin > 0:
                self.record("derivative" if der else "exterior", margin)
                return
        if (e1 >= e2 and y - x > 1) or s - r == 1:
            if y - x <= 1:
                raise ArithmeticError(
                    ("resolution", self.d, x, y, r, s, der, e1 / (Q * Q), e2 / (Q * Q))
                )
            z = (x + y) // 2
            self.rectangle(x, z, r, s, der)
            self.rectangle(z, y, r, s, der)
        else:
            z = (r + s) // 2
            assert r < z < s
            self.rectangle(x, y, r, z, der)
            self.rectangle(x, y, z, s, der)

    def band(self, x, y):
        assert x < y <= LIM * STEP and y - x <= BAND
        # Keep all high tail derivative terms positive through r=y+.25.
        margin = self.near(x, y)
        far = sum(p[0] * q[4] for p, q in zip(self.bounds(x, y), self.radial(FAR * STEP)))
        if margin is None or far + TOL >= Q * Q:
            if y - x < 8:
                raise ArithmeticError(("near or far", self.d, x, y, margin is None, far / Q**2))
            z = x + 4 * ((y - x) // 8)
            self.band(x, z)
            self.band(z, y)
            return
        self.record("inside", margin)
        self.record("far", Q * Q - far - TOL)
        # Entire unbounded vertical strips are covered. The overlap handles
        # the diagonal r=R without interval subtraction of equal values.
        self.rectangle(x, y, y // 4, y + BAND, 1)
        self.rectangle(x, y, y + BAND, FAR * STEP, 0)

    def small(self):
        # R<=1. Bound the scattered wave on every ray for r>=7/2.
        data = self.points(STEP)
        assert data[1][1].b < 0 and data[2][1].b < data[1][1].a
        tot = 0
        for l in range(N + 1):
            j, y = data[l]
            h = isqrt(j.lower() ** 2 + y.lower() ** 2)
            u, v = self.points(7 * STEP // 2)[l]
            wt = (2 if l else 1) if self.d == 2 else 2 * l + 1
            tot += wt * up(
                (j.mag() if l else h) * ceilroot(u.mag() ** 2 + v.mag() ** 2), h * (P // Q)
            )
        assert 100 * (tot + Q // 10**6) < 92 * Q
        return tot / Q

    def run(self, lo=1, hi=LIM):
        small = self.small()
        for k in range(lo * 4, hi * 4):
            self.band(k * BAND, (k + 1) * BAND)
        return dict(
            dimension=self.d,
            from_size=lo,
            through=hi,
            small_bound_truncated=small,
            margins_millionths=self.minima,
            **self.stats,
        )


def check_tails():
    # j'_l(x) = l/x j_l(x)-j_{l+1}(x); both Bessel conventions use the
    # same majorant (x/2)^l/l!. Each weighted majorant has ratio < 1/2.
    x = F(LIM) + F(1, 4)
    l = N + 1
    b = (x / 2) ** l / factorial(l)
    bound = 2 * (2 * l + 1) * b * (1 + F(l) / x + x / (2 * l + 2))
    assert x <= 17 and l >= 37 and bound < F(1, 10**6)
    return float(bound)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser()
    parser.add_argument("--from-size", type=int, default=1)
    parser.add_argument("--through", type=int, default=LIM)
    parser.add_argument("--dimension", type=int, choices=(2, 3))
    a = parser.parse_args()
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    assert 1 <= a.from_size < a.through <= LIM
    checks = []
    for d in (a.dimension,) if a.dimension else (2, 3):
        value = Proof(d)
        checks.append(value.run(a.from_size, a.through))
    print(json.dumps(dict(tail=check_tails(), bounds=checks), indent=2))
