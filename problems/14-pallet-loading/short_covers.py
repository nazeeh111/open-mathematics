"""Index all-budget short-cover layouts for pallet loading.

Use decide(W,H,a,b,n) on the original five positive integer fields. None
is inconclusive. A positive plan supports zero-based tile queries directly.
No part of the decision or the indexing builds the packet arrays.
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


def _covered(K, h, J):
    step = (K - 1) * (h - J) + 1
    return K >= 3 and h > 0 and J > 0 and (step <= 0 or J % step == 0)


def budget(K, h, J, t):
    """Least integer layout budget under the all-budget theorem."""
    _check(K, h, J, t)
    if not _covered(K, h, J):
        raise ValueError("outside the all-budget family")
    B = (K - 1) * h + 1 + J
    return _ceil((K * B - J) * t, (K - 1) * ((K + 1) * B - J))


class _Block:
    """One batch of double covers, with a formula for every diagonal."""

    def __init__(self, K, h, J, g, e):
        self.K, self.h, self.J = K, h, J
        self.s = K * h + J
        self.L = self.s + 1
        self.f = (K - 1) * self.L - h
        self.M = self.f + self.s
        self.B = self.L - h
        self.q = _ceil(e, K - 1)
        self.u = (K - 1) * self.q - e
        step = max(1, self.B - K * J)
        self.extra = self.u * h // step * step
        self.m = g + self.q
        self.d = K * g + e
        self.t = K * self.d - g
        if not (
            K >= 3
            and _covered(K, h, J)
            and g >= 1
            and self.q >= 0
            and 0 <= self.u <= K - 2
            and self.m * J + self.extra >= self.q * self.B
        ):
            raise ValueError("inadmissible group parameters")
        self.stop = self.m + K
        self.P = (K + 1) * self.m - self.q

    def start(self, i):
        """First possible deletion of label i, with zero-based indexing."""
        return i * self.J + self.extra if i > 0 else 0

    def label(self, p):
        return max(0, (p - self.extra) // self.J)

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
        for z, sign in ((0, 1), (self.m, -1), (self.K + 1, -1), (self.stop + 1, 1)):
            n = max(0, c - z)
            tri = n * (n + 1) // 2
            total += sign * ((z * tri + n * (n - 1) * (n + 1) // 3) if moment else tri)
        if c > self.K and self.q:
            groups = min(self.q, _ceil((c - self.K) * self.J + self.extra, self.B))
            if moment:
                total -= groups * self.K + _sum_floor(
                    groups - 1, self.B, self.B - self.extra, self.J
                )
            else:
                total -= groups
        return total

    def Rprefix(self, c, moment=False):
        n = min(self.u, max(0, c - 1))
        return n * (n + 1) // 2 if moment else n

    def through(self, z):
        """Number of lanes in all layers up through z."""
        l = -z
        r = l + self.K - 2
        L = self.Pprefix(l) - self.Rprefix(l)
        R = self.Pprefix(r) - self.Rprefix(r)
        weighted = (
            self.Pprefix(r, True)
            - self.Rprefix(r, True)
            - self.Pprefix(l, True)
            + self.Rprefix(l, True)
        )
        return (
            weighted
            + (z + 1) * (R - L)
            + (self.K - 1) * (self.P - self.u - R)
            - self.u
            + self.Rprefix(l - 1)
        )

    def locate(self, lane):
        if type(lane) is not int or not 0 <= lane < self.t:
            raise IndexError("lane out of bounds")
        z = _first(1 - self.stop, self.K - 2, lambda z: self.through(z) > lane)
        return _Layer(self, z, lane)

    def V(self, v, Z, x):
        """Number of double jobs before band v at column x on diagonal Z."""
        if not v:
            return 0
        k = -Z
        if x > self.B:
            return int(1 <= k <= min(self.u, v))
        count = max(0, min(k + 1, self.m) - max(0, k - v))
        a = k - self.K
        if a >= 0:
            j = _ceil(self.start(a), self.B)
            if j < self.q and j * self.B < self.start(a + 1):
                count -= int(k - self.label(j * self.B + x - 1) <= v)
        return count

    def simple(self, z, n):
        """Simple covers starting at z and repeating at a round strictly below n."""
        v, x = divmod(max(0, min(n - 1, self.f)), self.L)
        return (
            self.Pprefix(v - z + 1)
            - self.Pprefix(1 - z)
            - self.Rprefix(v - z)
            + self.Rprefix(-z)
            - self.V(v, z - v, x + 1)
        )


class _Label:
    """An individual double cover. Rows are zero based, columns one based."""

    def __init__(self, block, i):
        self.b = block
        self.u = block.u if i == 0 else 0
        self.holes = block.holes(i)
        self.p = block.B - sum(n for row, _, n in self.holes if row == 0)
        self.y = block.B - sum(n for row, _, n in self.holes if row == block.K)
        self.last = block.M - self.y + 1

    def middle_rank(self, n):
        """Earlier long count at a given short rank, including unassigned jobs."""
        b = self.b
        v, x = divmod(n - 1, b.L)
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
        return b.s - (v + 1) * b.h - z + b.h * min(v, self.u)

    def middle_round(self, r):
        """Earlier long count of the assigned middle job at round r."""
        if not self.p <= r <= self.last:
            return None
        b = self.b
        k = r + 1
        for row, x, w in self.holes:
            left = row * b.B + x + min(self.u, max(0, row - 1)) * b.h
            if k >= left:
                k += w
        pos = k - b.B - 1
        if pos < self.u * b.L:
            v, x = divmod(pos, b.L)
        else:
            v, x = divmod(pos - self.u * b.h, b.B)
        return r - v * b.L - x - 1


class _Layer:
    """Data for one lane, retaining only its own and adjoining cover labels."""

    def __init__(self, b, z, lane):
        self.b, self.z, self.lane = b, z, lane
        before = b.through(z - 1)
        self.local = lane - before
        self.Q = b.simple(z, b.f + 1)
        self.past = (
            before
            - (b.P - b.Pprefix(1 - z))
            + (b.u - b.Rprefix(-z))
            + max(0, b.m - max(0, 1 - z))
        )
        self.lead, self.mid, self.tail = [
            _Label(b, i) if 0 <= i < b.m else None for i in (-z, -z - 1, -z - 2)
        ]

    def rank(self, n):
        """All short jobs at rank n, grouped by earlier long count."""
        b, z = self.b, self.z
        left = self.Q - b.simple(z, n) + int(self.lead is not None and n <= self.lead.p)
        right = b.simple(z + 1, n + b.L) + int(
            self.tail is not None and n > b.f - self.tail.y
        )
        yield 0, left
        if self.mid:
            j = self.mid.middle_rank(n)
            if j is not None:
                yield j, 1
        yield b.s, right

    def prior(self, n):
        """Earlier long count of this lane's nth short job."""
        i = self.local
        for j, w in self.rank(n):
            if i < w:
                return j
            i -= w
        raise ArithmeticError("inconsistent layer count")

    def active(self, r):
        """Assigned jobs at round r, grouped by earlier long count."""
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
            b.s,
            b.simple(z + 1, r + 1) + int(self.tail is not None and r >= self.tail.last),
        )

    def offset(self, r, j):
        """Left offset in units of the width difference, relative to lane*U."""
        b, z = self.b, self.z
        credit = (
            self.past
            + b.simple(z, r)
            + int(self.lead is not None and r > self.lead.p)
            + int(self.mid is not None and r > self.mid.last)
        )
        for value, count in self.active(r):
            if value < j:
                credit += count
            elif value == j and count:
                n = r - j
                left = sum(w for j0, w in self.rank(n) if j0 < j)
                credit += min(count, max(0, self.local - left))
        return self.lane - credit

    def packet(self, r):
        """Return (long, offset) in this lane's one-based round r."""
        b = self.b
        if type(r) is not int or not 1 <= r <= b.M:
            raise IndexError("round out of range")
        n = _first(1, b.f + 1, lambda n: n + self.prior(n) >= r)
        if n <= b.f and n + self.prior(n) == r:
            return False, self.offset(r, r - n)
        return True, self.offset(r, r - n)

    def address(self, k, p, q):
        """Tile k of this lane, packet sizes p (long) and q (short)."""
        b = self.b
        n = _first(1, b.f + 1, lambda n: n * q + self.prior(n) * p > k) - 1
        remain = k - n * q
        after = self.prior(n + 1) if n < b.f else b.s
        if remain < after * p:
            j, col = divmod(remain, p)
            long = True
        else:
            j, col = after, remain - after * p
            long = False
        return long, self.offset(n + j + 1, j), n, j, col


def _address(K, h, J, d, lane, k, p, q):
    """Return long, left offset, earlier short, earlier long, in-packet column."""
    B = (K - 1) * h + 1 + J
    g = _ceil(B * d - J * d, K * B - J)
    e = d - K * g
    if e >= 0:
        return _Block(K, h, J, g, e).locate(lane).address(k, p, q)
    blocks, tail = divmod(d, K)
    if lane < blocks * (K * K - 1):
        shift, i = divmod(lane, K * K - 1)
        value, off, n, j, col = _Block(K, h, J, 1, 0).locate(i).address(k, p, q)
        return value, off + K * shift, n, j, col
    lane -= blocks * (K * K - 1)
    if tail > 1:
        value, off, n, j, col = (
            _Block(K, h, J, 1, tail - K).locate(lane).address(k, p, q)
        )
        return value, off + K * blocks, n, j, col
    s = K * h + J
    head = lane * (s + 1)
    if k < head * q:
        n, col = divmod(k, q)
        return False, blocks * K + 1, n, 0, col
    k -= head * q
    if k < s * p:
        j, col = divmod(k, p)
        return True, blocks * K, head, j, col
    n, col = divmod(k - s * p, q)
    return False, blocks * K, head + n, s, col


@dataclass(frozen=True)
class Plan:
    """Compressed packing certificate, in the original units."""

    K: int
    h: int
    J: int
    t: int
    a: int
    b: int
    p: int
    q: int
    transpose: bool = False

    def __post_init__(self):
        _check(self.K, self.h, self.J, self.t, self.a, self.b, self.p, self.q)
        if type(self.transpose) is not bool:
            raise ValueError("axis flag must be boolean")
        if not _covered(self.K, self.h, self.J):
            raise ValueError("outside the all-budget family")
        if not (0 < self.s * (self.b - self.a) < self.a and self.delta > 0):
            raise ValueError("need 0 < s(b-a) < a and pa > qb")

    @property
    def s(self):
        return self.K * self.h + self.J

    @property
    def f(self):
        return (self.K - 1) * (self.s + 1) - self.h

    @property
    def d(self):
        return budget(self.K, self.h, self.J, self.t)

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
        """Read one tile in the input axes without materializing the layout."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError("tile index out of range")
        lane, k = divmod(index, self.f * self.q + self.s * self.p)
        long, off, n, j, col = _address(
            self.K, self.h, self.J, self.d, lane, k, self.p, self.q
        )
        w, h = (self.a, self.b) if long else (self.b, self.a)
        x = lane * self.q * self.b + off * self.delta + col * w
        y = n * self.a + j * self.b
        return Rectangle(y, x, h, w) if self.transpose else Rectangle(x, y, w, h)


def verify(W, H, a, b, n, plan):
    """Check a YES certificate. Existence follows from the short-cover construction."""
    _check(W, H, a, b, n)
    if type(plan) is not Plan:
        return False
    try:
        Plan.__post_init__(plan)
    except (TypeError, ValueError, AttributeError):
        return False
    if plan.transpose:
        W, H = H, W
    return (
        (plan.a, plan.b) == tuple(sorted((a, b)))
        and plan.height <= H
        and plan.width <= W
        and plan.count >= n
    )


def thresholds(W, H, a, b, n):
    """Find the priced family only. Each returned plan gives the least width."""
    _check(W, H, a, b, n)
    a, b = sorted((a, b))
    if a == b:
        return ()
    out = []
    for flip, Y in ((False, H), (True, W)):
        M, w = divmod(Y, a)
        s = w // (b - a)
        f = M - s
        if not (f > s > 0 and (f - 1) * (b - a) < a):
            continue
        K = _ceil(f, s + 1) + 1
        h = (K - 1) * (s + 1) - f
        J = s - K * h
        if not (_covered(K, h, J)):
            continue
        x = n * a // (f * a + s * b)
        y, rem = divmod(n - f * x, s)
        if rem or not (0 < x < y and x * b < y * a and (f - 1) * y < f * x):
            continue
        t = gcd(x, y)
        p, q = y // t, x // t
        plan = Plan(K, h, J, t, a, b, p, q, flip)
        if plan.d * plan.delta * p <= b + pow(q, -1, p) * plan.delta:
            out.append(plan)
    return tuple(out)


class Decision(NamedTuple):
    fits: bool
    witness: Plan | None
    upper: int | None


def decide(W, H, a, b, n):
    """Return YES, NO or None for inconclusive on the original five integers."""
    for plan in thresholds(W, H, a, b, n):
        if plan.width <= (H if plan.transpose else W):
            return Decision(True, plan, None)
        return Decision(False, None, n - 1)
    return None


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("W", "H", "a", "b", "n"):
        parser.add_argument(name, type=int)
    parser.add_argument("--tile", type=int)
    args = parser.parse_args()
    data = (args.W, args.H, args.a, args.b, args.n)
    try:
        ans = decide(*data)
        if ans is None:
            print("Inconclusive")
        elif not ans.fits:
            print("No, at most", ans.upper)
        else:
            print("Yes", ans.witness)
            if args.tile is not None:
                print(ans.witness.tile(args.tile))
    except (IndexError, ValueError) as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()
