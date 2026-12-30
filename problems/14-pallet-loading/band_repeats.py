"""Exact extra widths from repeated bands for pallet loading.

Use decide(W,H,a,b,n) on the original five positive integer fields. None
is inconclusive. A positive plan supports zero-based tile queries directly.
No part of the decision or the indexing builds the packet arrays. The diagonal sums follow short_covers.py.
"""

from dataclasses import dataclass
from math import gcd
from typing import NamedTuple


class Rectangle(NamedTuple):
    x: int
    y: int
    w: int
    h: int


def _check(*values):
    if any(type(v) is not int or v < 1 for v in values):
        raise ValueError("positive integer required")


def _ceil(x, y):
    return -(-x // y)


def _sum_floor(n, a, b, m):
    """Sum floor((a*i+b)/m) for 0<=i<n and nonnegative parameters."""
    total = 0
    while n > 0:
        q, a = divmod(a, m)
        r, b = divmod(b, m)
        total += q * n * (n - 1) // 2 + r * n
        n, b = divmod(a * n + b, m)
        a, m = m, a
    return total


def _first(low, high, test):
    """First point satisfying a monotone predicate, or the upper sentinel."""
    while low < high:
        mid = (low + high) // 2
        if test(mid):
            high = mid
        else:
            low = mid + 1
    return low


class Profile(NamedTuple):
    f: int
    s: int
    K: int
    R: int
    e: int
    B: int
    J: int
    C: int
    h: int

    def saving(self, t):
        return self.C * t // (self.K * self.C - self.h)

    def least(self, a):
        return _ceil(self.C * a, self.h)

    def residue(self, a):
        return (-self.C * a) % self.h

    def groups(self, a):
        """Consecutive label ranges (first, count, number of extended rows).

        Return None when this sufficient construction is unavailable.
        """
        c = self.least(a)
        D = self.e * c - self.R * a
        u = self.residue(a)
        if not u:
            return ((0, D, 0),)
        divisor = max(1, self.B - self.K * self.J)
        height = self.K - 2
        full, partial = divmod(u, height)
        used = full + bool(partial)
        if (
            used > D
            or (used - 1) * (self.e - 1) >= self.B
            or (height % divisor and used != D)
        ):
            return None
        return tuple(
            (i, w, r)
            for i, w, r in (
                (0, full, height),
                (full, int(bool(partial)), partial),
                (used, D - used, 0),
            )
            if w
        )

    def pieces(self, t):
        """Yield (multiplicity, improvement, lanes, saving) of each block."""
        c = self.saving(t)
        a = self.h * c // self.C
        first = self.residue(1)
        v = self.residue(a)
        if a and self.groups(a) is None:
            if not first or self.groups(1) is None:
                raise ValueError("outside the repeated-band construction")
            n = v // first
            b = self.least(1)
            yield n, 1, self.K * b - 1, b
            a -= n
            c -= n * b
            t -= n * (self.K * b - 1)
        if a:
            b = self.least(a)
            yield 1, a, self.K * b - a, b
            c -= b
            t -= self.K * b - a
        if c:
            yield c, 0, self.K, 1
            t -= self.K * c
        if t:
            yield t, 0, 1, 0


def profile(f, s):
    """Compute parameters when the rank bound is stricter and groups fit."""
    _check(f, s)
    if not 2 <= f <= s:
        return None
    R = f - 1
    K = 1 + _ceil(s, R)
    e = (K - 1) * R - s
    if not (e > 0 and f > K * e):
        return None
    B = R - e
    J = f - K * e
    if J % max(1, B - K * J):
        return None
    return Profile(f, s, K, R, e, B, J, (K - 1) * R - 1, (K - 1) * e - 1)


def supported(f, s, t):
    _check(f, s, t)
    b = profile(f, s)
    if b is None:
        return False
    a = b.h * b.saving(t) // b.C
    return b.groups(a) is not None or b.groups(1) is not None


class _Block:
    """One batch of exceptional tracks, with arithmetic counts per diagonal."""

    def __init__(self, spec, a):
        self.f, self.s, self.K, self.R, self.e, self.B, self.J, _C, _h = spec
        c = spec.least(a)
        self.M = self.f + self.s
        self.u = spec.residue(a)
        self.strips = spec.groups(a)
        self.extra = self.u * self.e
        self.D = self.e * c - self.R * a
        self.q = self.D - a
        self.t = self.K * c - a
        self.d = self.t - c
        if not (
            a >= 1
            and self.strips is not None
            and self.q >= 1
            and all(l * self.e + self.J < self.B for i, w, l in self.strips)
            and self.D * self.J + self.extra == self.q * self.B
        ):
            raise ValueError("inadmissible group parameters")
        self.stop = self.D + self.K
        self.P = (self.K + 1) * self.D - self.q

    def start(self, i):
        """First possible deletion of label i, with zero-based indexing."""
        return sum(
            max(0, min(w, i - left)) * (self.J + r * self.e)
            for left, w, r in self.strips
        )

    def extensions(self, i):
        return next(r for left, w, r in self.strips if left <= i < left + w)

    def label(self, p):
        for left, w, r in self.strips:
            size = self.J + r * self.e
            if p < w * size:
                return left + p // size
            p -= w * size
        raise IndexError("invalid omission index")

    def holes(self, i):
        """At most two deleted intervals (row, first column, length)."""
        pos = min(self.start(i), self.q * self.B)
        end = min(self.start(i + 1), self.q * self.B)
        out = []
        while pos < end:
            j, x = divmod(pos, self.B)
            length = min(end - pos, self.B - x)
            out.append((self.K + self.label(j * self.B) - i, x + 1, length))
            pos += length
        return sorted(out)

    def Pprefix(self, c, moment=False):
        """Sum P[-k] below k=c, optionally weighted by k."""
        c = max(0, min(c, self.stop))
        total = 0
        for z, sign in ((0, 1), (self.D, -1), (self.K + 1, -1), (self.stop + 1, 1)):
            n = max(0, c - z)
            tri = n * (n + 1) // 2
            total += sign * ((z * tri + n * (n - 1) * (n + 1) // 3) if moment else tri)
        if c > self.K and self.q:
            groups = min(self.q, _ceil(self.start(c - self.K), self.B))
            if moment:
                for i, w, r in self.strips:
                    start = self.start(i)
                    first = _ceil(start, self.B)
                    last = min(groups, _ceil(self.start(i + w), self.B))
                    if first < last:
                        total -= (last - first) * (self.K + i) + _sum_floor(
                            last - first,
                            self.B,
                            first * self.B - start,
                            self.J + r * self.e,
                        )
            else:
                total -= groups
        return total

    def Xprefix(self, c, moment=False):
        """Sum extension counts on diagonals -k for k<c, with optional weight k."""
        total = 0
        for i, w, r in self.strips:
            for shift, sign in ((0, 1), (w, -1), (r, -1), (w + r, 1)):
                z = i + 1 + shift
                n = max(0, c - z)
                tri = n * (n + 1) // 2
                total += sign * (
                    (z * tri + n * (n - 1) * (n + 1) // 3) if moment else tri
                )
        return total

    def through(self, z):
        """Number of lanes in all layers up through z."""
        l = -z
        r = l + self.K - 2
        L = self.Pprefix(l) - self.Xprefix(l)
        R = self.Pprefix(r) - self.Xprefix(r)
        weighted = (
            self.Pprefix(r, True)
            - self.Xprefix(r, True)
            - self.Pprefix(l, True)
            + self.Xprefix(l, True)
        )
        return (
            weighted
            + (z + 1) * (R - L)
            + (self.K - 1) * (self.P - self.u - R)
            - self.u
            + self.Xprefix(l - 1)
        )

    def locate(self, lane):
        if type(lane) is not int or not 0 <= lane < self.t:
            raise IndexError("lane out of bounds")
        z = _first(1 - self.stop, self.K - 2, lambda z: self.through(z) > lane)
        return _Layer(self, z, lane)

    def V(self, v, Z, x):
        """Number of exceptional jobs before band v at column x on diagonal Z."""
        if not v:
            return 0
        k = -Z
        if x > self.B:
            return sum(
                max(0, min(i + w, k) - max(i, k - min(r, v))) for i, w, r in self.strips
            )
        count = max(0, min(k + 1, self.D) - max(0, k - v))
        a = k - self.K
        if a >= 0:
            j = _ceil(self.start(a), self.B)
            if j < self.q and j * self.B < self.start(a + 1):
                count -= int(k - self.label(j * self.B + x - 1) <= v)
        return count

    def simple(self, z, n):
        """Ordinary tracks starting at z with prefix length strictly below n."""
        v, x = divmod(max(0, min(n - 1, self.s)), self.R)
        return (
            self.Pprefix(v - z + 1)
            - self.Pprefix(1 - z)
            - self.Xprefix(v - z)
            + self.Xprefix(-z)
            - self.V(v, z - v, x + 1)
        )


class _Label:
    """An individual exceptional track. Rows are zero based, columns one based."""

    def __init__(self, block, i):
        self.b = block
        self.u = block.extensions(i)
        self.holes = block.holes(i)
        self.p = block.B - sum(n for row, _, n in self.holes if row == 0)
        self.y = block.B - sum(n for row, _, n in self.holes if row == block.K)
        self.last = block.M - self.y + 1

    def middle_rank(self, n):
        """Earlier short count at a given tall rank."""
        b = self.b
        v, x = divmod(n - 1, b.R)
        if v >= self.u and x >= b.B:
            return None
        z = 0
        for row, y, w in self.holes:
            if row < v + 1:
                z += w
            elif row == v + 1:
                if y <= x + 1 < y + w:
                    return None
                if y + w <= x + 1:
                    z += w
        return b.f - (v + 1) * b.e - z + b.e * min(v, self.u)

    def middle_round(self, r):
        """Earlier short count of the middle job at round r."""
        if not self.p + 2 <= r <= self.last - 2:
            return None
        b = self.b
        k = r - 1
        for row, x, w in self.holes:
            left = row * b.B + x + min(self.u, max(0, row - 1)) * b.e
            if k >= left:
                k += w
        pos = k - b.B - 1
        if pos < self.u * b.R:
            v, x = divmod(pos, b.R)
        else:
            v, x = divmod(pos - self.u * b.e, b.B)
        return r - v * b.R - x - 1


class _Layer:
    """Data for one lane, retaining only its own and adjoining track labels."""

    def __init__(self, b, z, lane):
        self.b, self.z, self.lane = b, z, lane
        before = b.through(z - 1)
        self.local = lane - before
        self.Q = b.simple(z, b.s + 1)
        self.past = (
            before
            - (b.P - b.Pprefix(1 - z))
            + (b.u - b.Xprefix(-z))
            + max(0, b.D - max(0, 1 - z))
        )
        self.lead, self.mid, self.tail = [
            _Label(b, i) if 0 <= i < b.D else None for i in (-z, -z - 1, -z - 2)
        ]

    def rank(self, n):
        """All tall jobs at rank n, grouped by earlier short count."""
        b, z = self.b, self.z
        left = self.Q - b.simple(z, n) + int(self.lead is not None and n <= self.lead.p)
        right = b.simple(z + 1, n + b.R) + int(
            self.tail is not None and n > b.s - self.tail.y
        )
        yield 0, left
        if self.mid:
            j = self.mid.middle_rank(n)
            if j is not None:
                yield j, 1
        yield b.f, right

    def prior(self, n):
        """Earlier short count of this lane's nth tall job."""
        i = self.local
        for j, w in self.rank(n):
            if i < w:
                return j
            i -= w
        raise ArithmeticError("inconsistent layer count")

    def active(self, r):
        """Tall jobs at round r, grouped by earlier short count."""
        b, z = self.b, self.z
        yield (
            0,
            self.Q - b.simple(z, r) + int(self.lead is not None and r <= self.lead.p),
        )
        if self.mid:
            j = self.mid.middle_round(r)
            if j is not None:
                yield j, 1
        yield (
            b.f,
            b.simple(z + 1, r - 1) + int(self.tail is not None and r >= self.tail.last),
        )

    def offset(self, r, j):
        """Left offset in units of the width difference, relative to lane*U."""
        b, z = self.b, self.z
        credit = (
            self.past
            + b.simple(z, r)
            + int(self.lead is not None and r > self.lead.p)
            + int(self.mid is not None and r > self.mid.last - 2)
        )
        for value, count in self.active(r):
            if value < j:
                credit += count
            elif value == j and count:
                n = r - j
                left = sum(w for j0, w in self.rank(n) if j0 < j)
                credit += min(count, max(0, self.local - left))
        return credit

    def packet(self, r):
        """Return (long, offset) in this lane's one-based round r."""
        b = self.b
        if type(r) is not int or not 1 <= r <= b.M:
            raise IndexError("round out of range")
        n = _first(1, b.s + 1, lambda n: n + self.prior(n) >= r)
        if n <= b.s and n + self.prior(n) == r:
            return True, self.offset(r, r - n)
        return False, self.offset(r, r - n)

    def address(self, k, p, q):
        """Tile k of this lane, packet sizes p (long) and q (short)."""
        b = self.b
        n = _first(1, b.s + 1, lambda n: n * p + self.prior(n) * q > k) - 1
        remain = k - n * p
        after = self.prior(n + 1) if n < b.s else b.f
        if remain < after * q:
            j, col = divmod(remain, q)
            long = False
        else:
            j, col = after, remain - after * q
            long = True
        return long, self.offset(n + j + 1, j), n, j, col


@dataclass(frozen=True)
class Plan:
    f: int
    s: int
    t: int
    p: int
    q: int
    a: int
    b: int
    transpose: bool = False

    def __post_init__(self):
        _check(self.f, self.s, self.t, self.p, self.q, self.a, self.b)
        if type(self.transpose) is not bool:
            raise ValueError("bad axis flag")
        if not (
            0 < self.s * (self.b - self.a) < self.a
            and self.delta > 0
            and supported(self.f, self.s, self.t)
        ):
            raise ValueError("outside the repeated-band construction")

    @property
    def d(self):
        return self.t - profile(self.f, self.s).saving(self.t)

    @property
    def height(self):
        return self.f * self.a + self.s * self.b

    @property
    def count(self):
        return self.t * (self.f * self.q + self.s * self.p)

    @property
    def delta(self):
        return self.p * self.a - self.q * self.b

    @property
    def width(self):
        return self.t * self.q * self.b + self.d * self.delta

    def tile(self, index):
        """Zero-based, original units and axes. No table expansion."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError("invalid tile address")
        lane, k = divmod(index, self.f * self.q + self.s * self.p)
        spec = profile(self.f, self.s)
        shift = 0
        for copies, improve, size, saving in spec.pieces(self.t):
            width = size * self.q * self.b + (size - saving) * self.delta
            if lane >= copies * size:
                lane -= copies * size
                shift += copies * width
                continue
            copy, i = divmod(lane, size)
            shift += copy * width + i * self.q * self.b
            if improve:
                layer = _Block(spec, improve).locate(i)
                wide, off, n, j, col = layer.address(k, self.p, self.q)
            else:
                head = min(i * (self.f - 1), self.s)
                if k < head * self.p:
                    n, col = divmod(k, self.p)
                    wide, off, j = True, i - 1, 0
                elif k < head * self.p + self.f * self.q:
                    j, col = divmod(k - head * self.p, self.q)
                    wide, off, n = False, i, head
                else:
                    n, col = divmod(k - self.f * self.q, self.p)
                    wide, off, j = True, i, self.f
            w, h = (self.a, self.b) if wide else (self.b, self.a)
            x, y = shift + off * self.delta + col * w, n * self.b + j * self.a
            return Rectangle(y, x, h, w) if self.transpose else Rectangle(x, y, w, h)
        raise ArithmeticError("unassigned lane")


def verify(W, H, a, b, n, plan):
    """Check an affirmative plan without locating any tile."""
    _check(W, H, a, b, n)
    if type(plan) is not Plan:
        return False
    try:
        Plan.__post_init__(plan)
    except (ValueError, TypeError, AttributeError):
        return False
    if plan.transpose:
        W, H = H, W
    return (
        (plan.a, plan.b) == tuple(sorted((a, b)))
        and plan.count >= n
        and plan.width <= W
        and plan.height <= H
    )


def encode(W, H, a, b, n, plan):
    if not verify(W, H, a, b, n, plan):
        raise ValueError("invalid packing certificate")
    L = max(W, H, a, b, n).bit_length()
    return str(int(plan.transpose)) + "".join(
        format(v, f"0{L}b") for v in (plan.f, plan.s, plan.t, plan.p, plan.q)
    )


def read(W, H, a, b, n, bits):
    _check(W, H, a, b, n)
    L = max(W, H, a, b, n).bit_length()
    if type(bits) is not str or len(bits) != 1 + 5 * L or set(bits) - {"0", "1"}:
        return None
    fields = [int(bits[i : i + L], 2) for i in range(1, len(bits), L)]
    try:
        z = Plan(*fields, min(a, b), max(a, b), bits[0] == "1")
    except ValueError:
        return None
    return z if verify(W, H, a, b, n, z) else None


def thresholds(W, H, a, b, n):
    """Recover all promised minimum widths, with the given axis choices."""
    _check(W, H, a, b, n)
    a, b = sorted((a, b))
    if a == b:
        return ()
    out = []
    for flip, Y in ((False, H), (True, W)):
        M, w = divmod(Y, a)
        s = w // (b - a)
        f = M - s
        if not 2 <= f <= s:
            continue
        x = n * a // (f * a + s * b)
        y, rem = divmod(n - f * x, s)
        if rem or not (0 < x < y and x * b < y * a and (f - 1) * y < f * x):
            continue
        t = gcd(x, y)
        if not supported(f, s, t):
            continue
        p, q = y // t, x // t
        z = Plan(f, s, t, p, q, a, b, flip)
        if z.d * z.delta * p <= b + pow(q, -1, p) * z.delta:
            out.append(z)
    return tuple(out)


class Decision(NamedTuple):
    fits: bool
    witness: Plan | None
    upper: int | None


def decide(W, H, a, b, n):
    for z in thresholds(W, H, a, b, n):
        if z.width <= (H if z.transpose else W):
            return Decision(True, z, None)
        return Decision(False, None, n - 1)
    return None
