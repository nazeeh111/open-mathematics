"""Arithmetic rank access to primitive layers, without expanding the arrays."""

import itertools
from collections import Counter
from functools import lru_cache
from math import comb, gcd


def C(n, k):
    if k < 0 or n < k:
        return 0
    return comb(n, k)


def ceildiv(a, b):
    return -((-a) // b)


def differences(vals):
    out = []
    while vals:
        out.append(vals[0])
        vals = [b - a for a, b in itertools.pairwise(vals)]
    return out


@lru_cache(maxsize=256)
def moments(n, a, b, q, d):
    """Sum binom(i,p)*binom(floor((a*i+b)/q),t), 0<=i<n and p+t<=d."""
    assert min(n, a, b, d) >= 0 and q > 0
    out = [[0] * (d + 1 - p) for p in range(d + 1)]
    if not n:
        return out
    A, a0 = divmod(a, q)
    B, b0 = divmod(b, q)
    if not a0:
        for p in range(d + 1):
            for t in range(d + 1 - p):
                coeff = differences(
                    [C(i, p) * C(A * i + B, t) for i in range(p + t + 1)]
                )
                out[p][t] = sum(x * C(n, i + 1) for i, x in enumerate(coeff))
        return out
    if A or B:
        lower = moments(n, a0, b0, q, d)
        for p in range(d + 1):
            for e in range(d + 1 - p):
                coeff = differences(
                    [C(i, p) * C(A * i + B, e) for i in range(p + e + 1)]
                )
                for l in range(d + 1 - p - e):
                    out[p][l + e] += sum(x * lower[r][l] for r, x in enumerate(coeff))
        return out
    Y = (a * (n - 1) + b) // q
    low = moments(Y, q, q - b + a - 1, a, d) if Y else None
    for p in range(d + 1):
        out[p][0] = C(n, p + 1)
        for t in range(1, d + 1 - p):
            if Y:
                out[p][t] = C(n, p + 1) * C(Y, t) - low[t - 1][p + 1]
    return out


@lru_cache(maxsize=8192)
def step_hist(H, Z, r, z):
    """CDF through z of floor(i*Z/H), i=0..H-1, convolved r times with nonnegative integers."""
    if z < 0:
        return 0
    if H == Z:
        return C(z + r + 1, r + 1) - C(z - H + r + 1, r + 1)
    n = min(H, ceildiv((z + 1) * H, Z))
    if r == 0:
        return n
    if n == 0:
        return 0
    if Z % H == 0:
        cs = differences(
            [
                ((-1) ** r) * comb(-z + (Z // H) * j - 1, r)
                if z - (Z // H) * j + r < 0
                else C(z - (Z // H) * j + r, r)
                for j in range(r + 1)
            ]
        )
        return sum(v * C(n, j + 1) for j, v in enumerate(cs))
    m = moments(n, Z, 0, H, r)[0]
    return sum((-1) ** j * C(z + r - j, r - j) * m[j] for j in range(r + 1))


class Table:
    """Layer populations as sums of truncated simplex counts."""

    def __init__(self, k, s, h, op):
        assert 1 <= h < s and gcd(s, h) == 1 and (s <= k * h)
        self.k, self.s, self.h, self.op = k, s, h, op
        self.M = k * h - s
        self.sign = 1 if op else -1
        self.beta = k - 1 if op else 0
        self.lo = None
        if not self.M:
            self.lab = {(1, 1, 0, 0, 1): 1}
            self.col = {(k, k, 0, 0, 1): 1}
        elif s <= (k - 1) * h:
            if op:
                self.lab = {(h, self.M, 0, -self.M, 1): 1}
                self.col = {
                    (h, self.M, 1, -self.M, 1): 1,
                    (self.M, self.M, 0, -self.M, 1): -1,
                }
            else:
                self.lab = {(h, s, 0, 0, 1): 1}
                self.col = {(s, s, 0, 0, 1): 1}
        else:
            self.lo = lo = Table(k, h, self.M, not op)
            self.lab = self.trans(lo.col, 0, 0)
            self.col = Counter(self.trans(lo.col, 1, 0))
            self.col.subtract(self.trans(lo.lab, 0, self.beta))
            self.col = {key: v for key, v in self.col.items() if v}
        self.bot = min(
            a + min(0, sgn * ((H - 1) * Z // H)) for H, Z, r, a, sgn in self.col
        )
        self.top = max(
            a + (k - 1) * r + max(0, sgn * ((H - 1) * Z // H))
            for H, Z, r, a, sgn in self.col
        )
        self.color_cdf = lru_cache(maxsize=8192)(self._color_cdf)
        self.labels = lru_cache(maxsize=8192)(self._labels)
        self.cut = self.color_cdf
        self.CF = lru_cache(maxsize=None)(self._CF)
        self.G = lru_cache(maxsize=None)(self._G)

    def trans(self, terms, add, shift):
        """Reflect a lower population if needed, shift and add convolutions."""

        ret = Counter()
        for (H, Z, r, a, sgn), w in terms.items():
            origin = a if self.op else -a - (self.k - 1) * r
            ret[H, Z, r + add, origin + shift, sgn * self.sign] += w
        return dict(ret)

    def hist(self, terms, z):
        """Sum populations through level z by inclusion-exclusion."""
        n = 0
        for (H, Z, r, a, sgn), w in terms.items():
            p = z - a
            if sgn < 0:
                n += w * H * self.k**r
                p = r * (self.k - 1) - p - 1
                w = -w
            n += w * sum(
                (-1) ** j * C(r, j) * step_hist(H, Z, r, p - j * self.k)
                for j in range(r + 1)
            )
        return n

    def _color_cdf(self, z):
        return self.hist(self.col, z)

    def _labels(self, z):
        return self.hist(self.lab, z)

    def count(self, z):
        return self.color_cdf(z) - self.color_cdf(z - 1)

    def labn(self, z):
        return self.labels(z) - self.labels(z - 1)

    def base_cell(self, E, j):
        """Occupied flattened cell of the sole label at base layer E."""
        assert self.labn(E) == 1 and 0 <= j < self.s
        if not self.M:
            return j
        Z = self.M if self.op else self.s
        e = E + Z if self.op else E
        c = ceildiv(e * self.h, Z) * Z - e * self.h
        assert 0 <= c < self.h
        if self.op:
            return j if j < c else j + self.M
        return j + c

    def _G(self, E, j, p):
        """Count labels at layer E with rank j in flattened position <=p."""
        n = self.labn(E)
        if not n or j >= self.s:
            return 0
        if j < 0:
            return n
        if p < j:
            return 0
        if p >= j + self.M:
            return n
        if not self.lo:
            return int(self.base_cell(E, j) <= p)
        u, x = divmod(p, self.h)
        return n - self.lo.CF(self.sign * E, p - j, u, x)

    def _CF(self, L, x, v, j):
        """Count colors at layer L with key (ordered row, rank) at x <= (v,j)."""
        if v < 0:
            return 0
        if v >= self.k:
            return self.count(L)
        assert 0 <= x < self.h
        total = self.count(L)
        if total == 0:
            return 0
        u = v if self.op else self.k - 1 - v
        E = L - u
        earlier = (
            self.labels(L) - self.labels(E)
            if self.op
            else self.labels(E - 1) - self.labels(L - self.k)
        )
        if not self.M:
            return int((L if self.op else self.k - 1 - L, L) <= (v, j))
        if not self.lo:
            if not self.op:
                idx = L * self.h + x
                n, r = divmod(idx, self.s)
                return int((self.k - 1 - (L - n * self.s // self.h), r) <= (v, j))
            m = L + self.M
            if 0 <= m < self.M:
                n = (m * self.h + x) // self.M
                lost = m - n * self.M // self.h
                earlier -= int(lost < u)
            if self.labn(E):
                idx = u * self.h + x
                c = (
                    ceildiv((E + self.M) * self.h, self.M) * self.M
                    - (E + self.M) * self.h
                )
                pos = (
                    idx if idx < c else (idx - self.M if idx >= c + self.M else self.s)
                )
                if pos < self.s and pos <= j:
                    earlier += 1
            return earlier
        a = u * self.h + x - j
        if j < 0:
            a = self.M + 1
        elif j >= self.s - 1:
            a = 0
        rank = min(self.M, max(0, a))
        if a <= 0:
            val = self.labn(E)
        elif a > self.M:
            val = 0
        else:
            val = self.lo.CF(self.sign * E, a - 1, u, x - 1)
        base = self.sign * (L - self.beta)
        lost = self.lo.labn(base) - self.lo.G(
            base, x, (self.k - 1 - v) * self.M + rank - 1
        )
        return earlier + val - lost


def first(lo, hi, condition):
    """First true index in [lo,hi), or the sentinel hi."""
    while lo < hi:
        m = (lo + hi) // 2
        if condition(m):
            hi = m
        else:
            lo = m + 1
    return lo


class Primitive:
    """Direct packet and tile lookup when the long count is a multiple of d."""

    def __init__(self, k, d, g, scale=1, h=None):
        assert 1 <= g < d and gcd(d, g) == 1 and scale >= 1
        if d * d - k * d * g + g * g > 0:
            x, y = d, g
            while x < k * y:
                x, y = y, k * y - x
            assert x == k * y
        self.k, self.d, self.g, self.m = k, d, g, scale
        self.s = self.m * d
        self.h = self.m * g if h is None else h
        assert 0 < self.h <= self.m * g
        self.f = (k - 1) * (self.s + 1) - self.h
        self.t = k * d - g
        self.table = Table(k, self.t, d, True)

        self.locate = lru_cache(maxsize=4096)(self._locate)

    def _locate(self, i):
        assert 0 <= i < self.t
        a = self.table
        layer = first(a.bot, a.top + 1, lambda z: a.cut(z) > i)
        return layer, i - a.cut(layer - 1), a.count(layer)

    def more(self, layer, j, r):
        """Number of lanes in this layer having completed more than j longs before r."""
        if j >= self.s:
            return 0
        if j < 0:
            return self.table.count(layer)
        ell = (r - 1 - j + self.g * self.m) // (self.s + 1)
        index, sub = divmod(j, self.m)
        return self.table.CF(layer, index, ell, (r - 1 - ell - sub) // self.m)

    def previous(self, i, r):
        L, v, n = self.locate(i)
        return first(0, self.s, lambda j: self.more(L, j, r) < n - v)

    def active(self, L, r, j):
        """Number of active long jobs of earlier-long rank below j."""
        lo = max(0, ceildiv(r - self.s + 1, self.s + 1))
        hi = min(self.k - 1, (r + self.g * self.m) // (self.s + 1))
        val = 0
        for ell in range(lo, hi + 1):
            b, sub = divmod(r - ell, self.m)
            stop = min(self.d - 1, (j - 1 - sub) // self.m)
            a = self.table.G
            val += a(L - ell, b, ell * self.d + stop) - a(L - ell, b, ell * self.d - 1)
        return val

    def future(self, L, r):
        ell = (r + self.g * self.m) // (self.s + 1)
        out = self.table.labels(L - min(self.k, ell + 1))
        if 0 <= ell < self.k and ell * (self.s + 1) > r:
            out += self.table.G(L - ell, (r - ell) // self.m, ell * self.d - 1)
        return out

    def packet(self, i, r):
        assert 0 <= r < self.f + self.s
        L, v, n = self.locate(i)
        j = self.previous(i, r)
        total = n - self.more(L, j, r)
        earlier = self.active(L, r, j)
        same = self.active(L, r, j + 1) - earlier
        return (
            int(v >= total - same),
            self.future(L, r) + earlier + max(0, v - total + same),
            j,
        )

    def tile(self, a, b, p, q, index):
        """Use q long-horizontal tiles per A and p upright tiles per B."""
        delta = p * a - q * b
        assert 0 < a < b and self.s * (b - a) < a and delta > 0 and q > 0
        n = self.f * q + self.s * p
        assert 0 <= index < n * self.t
        i, j = divmod(index, n)
        L, v, total = self.locate(i)

        def started(x, shorts):
            return self.more(L, x, shorts + x + 1) >= total - v

        ns = first(0, self.s, lambda x: not started(x, (j - (x + 1) * p) // q))
        Amax = (j - ns * p) // q
        if ns < self.s and started(ns, Amax):
            Amax = first(0, Amax + 1, lambda a0: started(ns, a0))
        r = ns + Amax
        typ, offset, seen = self.packet(i, r)
        assert seen == ns
        w, z = (a, b) if typ else (b, a)
        loc = j - r * q - (p - q) * ns
        assert 0 <= loc < (p if typ else q)
        return i * q * b + offset * delta + loc * w, r * a + ns * (b - a), w, z


class Extended(Primitive):
    """Add a common prefix of long jobs to each lane after integral dilation."""

    def __init__(self, k, d, g, s, h):
        m, e = divmod(s, d)
        super().__init__(k, d, g, m, h)
        self.e = e
        self.s = s
        self.f = (k - 1) * (s + 1) - h

    def more(self, L, j, r):
        if j >= self.s:
            return 0
        if j < 0:
            return self.table.count(L)
        b = max(0, (j - self.e) // self.m)
        k0 = j - self.m * b
        ell = (r - 1 - j + self.g * self.m) // (self.s + 1)
        return self.table.CF(L, b, ell, (r - 1 - ell * (1 + self.e) - k0) // self.m)

    def added(self, L, ell, r, j):
        top = r - ell * (1 + self.e)
        hi = top // self.m
        lo = (top - min(j, self.e)) // self.m
        return self.table.CF(L, 0, ell, hi) - self.table.CF(L, 0, ell, lo)

    def active(self, L, r, j):
        lo = max(0, ceildiv(r - self.s + 1, self.s + 1))
        hi = min(self.k - 1, (r + self.g * self.m) // (self.s + 1))
        val = 0
        a = self.table.G
        for ell in range(lo, hi + 1):
            val += self.added(L, ell, r, j)
            b, sub = divmod(r - ell * (1 + self.e) - self.e, self.m)
            stop = min(self.d - 1, max(-1, (j - 1 - self.e - sub) // self.m))
            val += a(L - ell, b, ell * self.d + stop) - a(L - ell, b, ell * self.d - 1)
        return val

    def future(self, L, r):
        ell = (r + self.g * self.m) // (self.s + 1)
        out = self.table.labels(L - min(self.k, ell + 1))
        if 0 <= ell < self.k and ell * (self.s + 1) + self.e > r:
            b = (r - ell * (1 + self.e) - self.e) // self.m
            out += self.table.G(L - ell, b, ell * self.d - 1) - self.added(
                L, ell, r, self.e
            )
        return out
