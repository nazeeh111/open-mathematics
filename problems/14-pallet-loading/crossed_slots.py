"""Crossed vacancy tables and signed column slots.

All coordinates returned by tile_at are lower left corners in the original
orientation and units. The shape data can be transposed during recognition.
The tests determine the optimum throughout the family for k<=16.
Elsewhere the only unresolved request can be the area floor.

>>> maximum(1249,397,13,18)
2118
>>> maximum(1483,397,13,18)
2516
>>> decide(1249,397,13,18,2119)
False
>>> tile_at(1483,397,13,18,2516,1)
Tile(x=0, y=0, w=18, h=13)
>>> decide(101,78,5,7,225)
True
"""

from __future__ import annotations

from dataclasses import dataclass
from functools import cached_property, lru_cache
from itertools import pairwise
from math import gcd
from typing import NamedTuple


class Tile(NamedTuple):
    x: int
    y: int
    w: int
    h: int


def _remember(method):
    """Bound stored arithmetic per instance, with no global input registry."""
    return cached_property(
        lambda instance: lru_cache(maxsize=256)(method.__get__(instance))
    )


def _sum(n, m, d, f):
    """Sum floor((d*i+f)/m) over integers 0<=i<n by Euclidean division."""
    out = 0
    while True:
        q, d = divmod(d, m)
        out += q * n * (n - 1) // 2
        q, f = divmod(f, m)
        out += q * n
        if n * d + f < m:
            return out
        n, f = divmod(n * d + f, m)
        m, d = d, m


def _first_gt(length, prefix, target):
    lo, hi = 0, length
    while lo < hi:
        mid = (lo + hi) // 2
        if prefix(mid) > target:
            hi = mid
        else:
            lo = mid + 1
    return lo


def _tile(x, y, w, h, ncols, index):
    j, i = divmod(index, ncols)
    return Tile(x + i * w, y + j * h, w, h)


@dataclass(frozen=True)
class Slots:
    a: int
    b: int
    k: int
    m: int
    scale: int = 1
    transpose: bool = False

    def __post_init__(self):
        a, b, k, m = self.a, self.b, self.k, self.m
        if (
            type(self.transpose) is not bool
            or not all(type(v) is int for v in (a, b, k, m, self.scale))
            or min(k, a, b, self.scale) < 1
            or k + 1 >= min(a, b)
            or m < 0
            or gcd(a, b) != 1
        ):
            raise ValueError("outside crossed family")
        A = pow(a, -1, b)
        E = (a * A - 1) // b
        B, D = a - E, b - A
        if 2 * A >= b:
            raise ValueError("choose the other order of the tile sides")
        p = a * b
        S, T = a * A, b * B
        s = 1 + (k * E) // a
        v = s * a - k * E
        r = k * A - (s - 1) * b
        W = T + a * (m * b + r)
        H = S + b * (a + v)
        U = S + p
        n = (W * H - k) // p
        for key, value in zip(
            ("A", "B", "E", "D", "p", "S", "T", "s", "v", "r", "W", "H", "U", "n"),
            (A, B, E, D, p, S, T, s, v, r, W, H, U, n),
            strict=True,
        ):
            object.__setattr__(self, key, value)

    @classmethod
    def parse(cls, A0, B0, a0, b0, n=1):
        if not all(type(v) is int and v > 0 for v in (A0, B0, a0, b0, n)):
            raise ValueError("five positive integers required")
        g = gcd(a0, b0)
        for a, b in ((a0 // g, b0 // g), (b0 // g, a0 // g)):
            if min(a, b) < 3 or 2 * pow(a, -1, b) >= b:
                continue
            for W, H, transpose in (
                (A0 // g, B0 // g, False),
                (B0 // g, A0 // g, True),
            ):
                p = a * b
                k = W * H % p
                if not 0 < k < min(a, b) - 1:
                    continue
                base = cls(a, b, k, 0)
                m, ex = divmod(W - base.W, p)
                if not ex and m >= 0 and H == base.H:
                    return cls(a, b, k, m, g, transpose)
        raise ValueError("unsupported side lengths or wall residues")

    def z(self, j):
        """Initial group endpoint, before any changes of level."""
        return (j * self.a) % self.E if j < self.s else self.v

    @cached_property
    def row_test(self):
        if self.v >= self.E:
            return True
        return _sum(self.s, self.E, self.a, self.E - self.v - 1) == _sum(
            self.s, self.E, self.a, 0
        )

    @property
    def shifts(self):
        return self.b // self.A - 1

    @property
    def limit(self):
        return self.v - self.shifts * self.E

    @_remember
    def eligible(self, j):
        """Number of residues at most limit at indices 1 through j."""
        E, a, w = self.E, self.a, min(self.E - 1, self.limit)
        return 0 if w < 0 else j + _sum(j, E, a, a) - _sum(j, E, a, a + E - 1 - w)

    @_remember
    def select(self, rank):
        return _first_gt(self.s, self.eligible, rank - 1)

    @cached_property
    def savings(self):
        if self.s == 1 or self.limit < 0:
            return 0
        return self.eligible(self.s - 1)

    @cached_property
    def eta(self):
        """Upper bound on completely missed windows in Section 7."""
        w = self.v - 2 * self.E
        if self.s <= 1 or self.shifts != 1 or w < 0:
            return 0
        # For s>1, q=2 gives 0<=w<E here.
        return (
            self.s
            - 1
            + _sum(self.s - 1, self.E, self.a, self.a)
            - _sum(self.s - 1, self.E, self.a, self.a + self.E - 1 - w)
        )

    @cached_property
    def singletons(self):
        if self.v < self.B:
            return 0
        return (
            self.s
            + _sum(self.s - 1, self.E, self.a, self.a)
            - _sum(self.s - 1, self.E, self.a, self.a + self.E - 1 - (self.v - self.B))
        )

    @cached_property
    def triples(self):
        """The allowance for three consecutive marked gaps in Theorem 8.1."""
        q, E, a, w = self.shifts + 1, self.E, self.a, self.limit
        if q <= 3 or self.v < self.B or self.s <= 3 or w >= E:
            return 0
        t = a - q * E
        if w + t + 1 >= E - t:
            return 0
        return _sum(self.s - 3, E, a, 2 * a + E - w - t - 1) - _sum(
            self.s - 3, E, a, 2 * a + t
        )

    @cached_property
    def unpaid(self):
        """Maximum number of disjoint eligible triples in Section 9."""
        E = self.E
        w = self.v - 2 * E
        if self.s <= 1 or self.shifts != 1 or w < 0:
            return 0
        g = 3 * E - self.a
        n = (self.s - 1) * g // E
        blocks, r = divmod(w + g, 3 * g)
        if r >= g - 1:
            return n * blocks
        return n * blocks + _sum(n, g, E, E) - _sum(n, g, E, E + g - 1 - r)

    @cached_property
    def double(self):
        """Section 10's fourteen-vacancy family."""
        return self.k == 14 and self.unpaid == 1

    @cached_property
    def necessary(self):
        """Required width index, independently of the row test."""
        if self.v < self.B:
            return self.threshold
        if self.limit < self.E:
            return self.threshold - self.triples
        slack = self.r + self.A * self.singletons
        loss = min(
            self.unpaid, (self.b * self.eta + slack) // (4 * self.b), slack // self.b
        )
        return max(1, self.s - loss)

    @property
    def floor_fits(self):
        if not self.row_test or not self.m:
            return False
        if self.m >= self.threshold:
            return True
        if self.m < self.necessary:
            return False
        return None

    @property
    def staircase_threshold(self):
        """Width index required by the staircase construction of Section 4."""
        return 2 * self.s - 1 - self.savings

    @property
    def threshold(self):
        """Sufficient width index after the row test, sharp whenever it agrees with necessary."""
        return self.staircase_threshold - int(self.double)

    @_remember
    def construction(self):
        return FourteenPlan(self) if self.double else Plan(self)

    def _lower(self, index):
        """An elementary four-grid packing one below the area floor."""
        a, b = self.a, self.b
        u, w = self.T + self.m * self.p, self.S + self.p
        r, v = self.r, self.v
        for x, y, horizontal, cols, rows in (
            (0, 0, True, u // b, w // a),
            (u, 0, False, r, (w - 1) // b),
            (0, w, False, (u - 1) // a, v),
            (u, w, False, r, v),
        ):
            if index < cols * rows:
                width, height = (b, a) if horizontal else (a, b)
                return _tile(x, y, width, height, cols, index)
            index -= cols * rows
        raise ArithmeticError("incorrect lower packing count")

    def tile_at(self, rank, request=None):
        """One-based tile in a certified packing of the requested size."""
        if request is None:
            request = self.n if self.floor_fits is True else self.n - 1
        if type(request) is not int or not 1 <= request <= self.n:
            raise ValueError("request must lie between 1 and the area floor")
        if type(rank) is not int or not 1 <= rank <= request:
            raise IndexError("tile rank outside the request")
        if request == self.n:
            if self.floor_fits is not True:
                raise ValueError("no certified packing for the floor")
            raw = self.construction().read(rank - 1)
        else:
            raw = self._lower(rank - 1)
        x, y, w, h = (t * self.scale for t in raw)
        return Tile(y, x, h, w) if self.transpose else Tile(x, y, w, h)


class Prefix(NamedTuple):
    vacancies: int
    bars: int
    bigs: int
    stacks: int


class Group(NamedTuple):
    start: int
    end: int
    length: int
    backwards: bool
    valley: int
    peak: int


class Plan:
    """Staircase packing on the normalized board. Slots.construction selects the best plan."""

    def __init__(self, z):
        self.z = z
        self.threshold = z.staircase_threshold
        if not z.row_test:
            raise ValueError("staircase requires the row test")
        if z.m < self.threshold:
            raise ValueError(f"staircase requires width index at least {self.threshold}")
        self.W = z.W - (z.m - self.threshold) * z.p
        self.H = z.H

    @_remember
    def pair(self, j):
        """Return the physical reversal endpoints holding index j, if paired."""
        z = self.z
        if not z.savings:
            return
        n = z.eligible(j)
        if not n:
            return
        if n % 2:
            if n > z.savings:
                return
            a = z.select(n)
            b = z.select(n + 1)
        else:
            a = z.select(n - 1)
            b = z.select(n)
        if a <= j <= b:
            return a, b

    @_remember
    def lift(self, j):
        """The selected level at original vertex j."""
        z = self.z
        x = z.z(j)
        if not 0 < j < z.s or not z.savings or x > z.limit:
            return x
        a, b = self.pair(j)
        other = z.limit if b == z.s and a == j else z.z(b if a == j else a)
        return x + z.shifts * z.E * (x > other)

    @_remember
    def prefix(self, j):
        z = self.z
        return (j * z.a - self.lift(j)) // z.E

    @_remember
    def group(self, j):
        """Group number 1..s in physical order."""
        z = self.z
        if not 1 <= j <= z.s:
            raise IndexError(j)
        # The left cut is inside the reversed piece, including its valley.
        p = self.pair(j - 1)
        if p and j <= p[1]:
            lo, hi = p
            d = lo + hi + 1 - j
            a, b = self.lift(d - 1), self.lift(d)
            return Group(
                a,
                b,
                (z.a + a - b) // z.E,
                True,
                max(self.lift(lo), self.lift(hi)),
                min(self.lift(lo), self.lift(hi)),
            )
        a, b = self.lift(j - 1), self.lift(j)
        return Group(a, b, (z.a + a - b) // z.E, False, 0, 0)

    @_remember
    def count(self, j):
        """Number of vacancy columns in the first j physical groups."""
        p = self.pair(j)
        if p and p[0] < j < p[1]:
            return self.prefix(p[0]) + self.prefix(p[1]) - self.prefix(p[0] + p[1] - j)
        return self.prefix(j)

    @_remember
    def vertex(self, j):
        p = self.pair(j)
        if p and j in p:
            a, b = map(self.lift, p)
            return max(a, b) if j == p[0] else min(a, b)
        return self.lift(sum(p) - j if p else j)

    @_remember
    def hidden(self, j):
        z = self.z
        return bool(z.savings and 0 < j < z.s and z.z(j) <= z.limit)

    @_remember
    def dropped_left(self, j):
        """At a suppressed vertex, delete the incident left bar?"""
        if not self.hidden(j):
            return False
        g = self.group(j)
        return (g.start if g.backwards else g.end) == self.vertex(j)

    @_remember
    def holes_before(self, j):
        """Number of compressed cuts through j."""
        z = self.z
        return z.eligible(min(j, z.s - 1)) if z.savings and j > 0 else 0

    @_remember
    def through(self, j):
        """Linear track counts before cut j, after groups 1..j."""
        c = self.count(j)
        h = self.holes_before(j - 1)
        return Prefix(c, c + j - h - int(self.dropped_left(j)), j - h, h)

    @_remember
    def cut(self, j):
        z = self.z
        n, b, g, _ = self.through(j)
        return n + b * (z.S - 1) + g * z.T

    @_remember
    def bridge(self, j):
        """The big grid or stack at physical vertex j."""
        z = self.z
        x = self.cut(j)
        y = self.vertex(j) * z.b
        if not self.hidden(j):
            return Tile(x, y, z.T, z.U)
        if self.dropped_left(j):
            x -= 1
        else:
            x += 1 - z.T
        if not self.group(j).backwards:
            y += z.S
        return Tile(x, y, z.T, z.p)

    @_remember
    def base(self, j):
        """Origin of the bar chain, including the formal removed end bars."""
        z = self.z
        x = self.cut(j - 1)
        if not self.hidden(j - 1):
            x += z.T
        elif not self.dropped_left(j - 1):
            x -= z.S - 1
        return x

    @_remember
    def bounds(self, j):
        """Inclusive indices of bars that remain present."""
        g = self.group(j)
        lo = int(self.hidden(j - 1) and not self.dropped_left(j - 1))
        return lo, g.length - int(self.dropped_left(j))

    @_remember
    def bar(self, j, i):
        g = self.group(j)
        z = self.z
        l = g.end + i * z.E if g.backwards else g.start + z.a - i * z.E
        return Tile(self.base(j) + i * z.S, l * z.b, z.S - 1, z.S)

    @_remember
    def vacancy(self, j, i):
        """The marker between bars i and i+1."""
        u = self.bar(j, i)
        v = self.bar(j, i + 1)
        return Tile(v.x - 1, max(u.y, v.y), 1, 1)

    def objects(self):
        """Explicit expansion for auditing small boards only."""
        for j in range(self.z.s + 1):
            if j:
                lo, hi = self.bounds(j)
                for i in range(lo, hi + 1):
                    yield self.bar(j, i)
                for i in range(self.group(j).length):
                    yield self.vacancy(j, i)
            yield self.bridge(j)

    @_remember
    def _upper_cut(self, j):
        """An increasing upper estimate requiring only a residue count.

        Write C for the cumulative number of markers. Then j*a - E*C
        is a selected level, or the sum of a pair's two levels less an
        intervening level. Either lies in [0,a). The true cut therefore
        differs from this estimate by at most ceil(a/E)*S + S, including
        a possible dropped bar. Consecutive estimates grow by at least
        floor(a/E)*S, so only a bounded forward correction is needed.
        """
        z = self.z
        return (j * z.a // z.E) * z.S + (j - self.holes_before(j - 1)) * z.p

    def _index(self, x):
        z = self.z
        if x >= self.cut(z.s):
            return z.s
        j = _first_gt(z.s, self._upper_cut, x) - 1
        while j < z.s and self.cut(j + 1) <= x:
            j += 1
        return j

    @_remember
    def column(self, x):
        """Occupied area before x, and free y intervals with their phase at x."""
        z = self.z
        p, b, S, T, U = z.p, z.b, z.S, z.T, z.U
        if not 0 <= x <= self.W:
            raise IndexError(x)
        i = self._index(x)
        vac, bars, bigs, stacks = self.through(i)
        area = vac + bars * (S - 1) * S + bigs * T * U + stacks * T * p
        occupied = []

        def add(obj):
            nonlocal area
            u, v, w, h = obj
            area += max(0, min(w, x - u)) * h
            if u <= x < u + w:
                occupied.append((v, v + h))

        add(self.bridge(i))
        if x == self.W:
            return area, ()
        if i == z.s:
            positive = ((0, self.H),)
            neg = (0, 0)
        else:
            j = i + 1
            if self.hidden(j):
                add(self.bridge(j))
            g = self.group(j)
            if g.backwards:
                positive = ((0, b * g.peak), (b * g.end, b * g.valley + U))
            else:
                positive = ((0, b * g.start + U),)
            base = self.base(j)
            t, r = divmod(x - base, S)
            lo, hi = self.bounds(j)
            if t < 0:
                neg = (0, 0)
            else:
                assert t <= g.length
                area += max(0, t - lo) * (S - 1) * S + t
                if lo <= t <= hi:
                    add(self.bar(j, t))
                if r == S - 1:
                    assert t < g.length
                    add(self.vacancy(j, t))
                v0 = self.bar(j, 0).y
                vt = self.bar(j, t).y
                neg = (min(v0, vt), max(v0, vt) + S)
        cuts = sorted(
            {0, self.H, *[j for iv in positive + tuple(occupied) + (neg,) for j in iv]}
        )
        spans = []
        for v, w in pairwise(cuts):
            if any(l <= v < r for l, r in occupied):
                continue
            flag = int(any(l <= v < r for l, r in positive)) - int(neg[0] <= v < neg[1])
            assert flag in (0, 1)
            if spans and spans[-1][1] == v and spans[-1][2] == flag:
                spans[-1] = (spans[-1][0], w, flag)
            else:
                spans.append((v, w, flag))
        assert all((w - v) % b == 0 for v, w, _ in spans)
        return area, tuple(spans)

    @_remember
    def vertical_count(self, x):
        """Tile starts before x, adding any overhang to their swept area."""
        z = self.z
        area, spans = self.column(x)
        v = (
            self.H * x
            - area
            + sum((r - l) * ((flag - x) % z.a) for l, r, flag in spans)
        )
        assert v % z.p == 0
        return v // z.p

    def vertical_at(self, index):
        z = self.z
        x = _first_gt(self.W, self.vertical_count, index) - 1
        offset = index - self.vertical_count(x)
        for l, r, flag in self.column(x)[1]:
            if x % z.a != flag:
                continue
            n = (r - l) // z.b
            if offset < n:
                return Tile(x, l + offset * z.b, z.a, z.b)
            offset -= n
        raise ArithmeticError("invalid column count")

    def bridge_count(self, N):
        z = self.z
        h = self.holes_before(N - 1)
        return z.T * h + (N - h) * z.B * (z.b + z.A)

    def read(self, index):
        """Zero-based tile in the plan, including an optional added strip."""
        if type(index) is not int or not 0 <= index < self.z.n:
            raise IndexError(index)
        z = self.z
        a, b, p = z.a, z.b, z.p
        nbridges = self.bridge_count(z.s + 1)
        if index < nbridges:
            i = _first_gt(z.s + 1, self.bridge_count, index) - 1
            inside = index - self.bridge_count(i)
            x, y, w, _ = self.bridge(i)
            row, col = divmod(inside, w // b)
            return Tile(x + col * b, y + row * a, b, a)
        index -= nbridges
        nbars = self.through(z.s).bars * z.A * z.E
        if index < nbars:
            rank, inside = divmod(index, z.A * z.E)
            j = _first_gt(z.s, lambda t: self.through(t).bars, rank)
            i = self.bounds(j)[0] + rank - self.through(j - 1).bars
            x, y, w, _ = self.bar(j, i)
            row, col = divmod(inside, w // b)
            return Tile(x + col * b, y + row * a, b, a)
        index -= nbars
        nv = (self.W * self.H - z.k) // p - nbridges - nbars
        if index < nv:
            return self.vertical_at(index)
        index -= nv
        r = z.m - self.threshold
        if index < r * z.S:
            row, col = divmod(index, r * a)
            return Tile(self.W + col * b, row * a, b, a)
        row, col = divmod(index - r * z.S, r * b)
        return Tile(self.W + col * a, z.S + row * b, a, b)


def _fourteen(z):
    """The four lists in Table 1, in signed coordinates."""
    A, E = z.A, z.E
    G, g = 3 * A - z.b, 3 * E - z.a
    assert z.k == 14 and 4 * G < A < 5 * G and 4 * g < E < 5 * g
    h = z.a + z.v
    lo, hi = E - 4 * g, 2 * E - 5 * g
    half = (
        (7 * A, 4 * E - 4 * g),
        (7 * A + G, 2 * E - 4 * g),
        (8 * A + G, 3 * E - 4 * g),
        (6 * A + G, lo),
        (10 * A + G, 3 * E - 5 * g),
        (11 * A + G, hi),
        (12 * A, z.v),
    )
    holes = half + tuple((12 * A + G - c, 6 * E - 7 * g - d) for c, d in half)
    h10 = (
        (G, z.v - hi),
        (2 * A, 0),
        (4 * A - G, z.v - lo),
        (7 * A, 2 * E - 3 * g),
        (10 * A, lo),
        (12 * A, z.v),
        (14 * A - G, hi),
    )
    h01 = (
        (0, h - hi),
        (G, 0),
        (A, 4 * E - 2 * g),
        (3 * A, 3 * E - 3 * g),
        (4 * A, 4 * E - 3 * g),
        (5 * A, 5 * E - 3 * g),
        (5 * A + G, lo),
        (6 * A, h - lo),
        (6 * A + G, 2 * E - 4 * g),
        (7 * A + G, 3 * E - 4 * g),
        (8 * A + G, 4 * E - 4 * g),
        (10 * A + G, 3 * E - 5 * g),
        (11 * A, h),
        (11 * A + G, 0),
    )
    h11 = (
        (0, h - hi),
        (G, 0),
        (3 * A, 0),
        (4 * A - G, h - lo),
        (10 * A, lo),
        (11 * A, h),
        (14 * A - G, h),
        (14 * A, 0),
    )
    return holes, h10, h01, h11


class FourteenPlan:
    """One extra period saved by a vacant window in the fourth image."""

    def __init__(self, z):
        if not z.double or z.m < 5:
            raise ValueError("outside the fourteen-vacancy construction")
        self.z = z
        self.threshold = 5
        self.W, self.H = z.W - (z.m - 5) * z.p, z.H
        a, b, D, E = z.a, z.b, z.D, z.E
        X, Y = 14 * z.A, z.a + z.v
        holes, h10, h01, h11 = _fourteen(z)
        self._holes = tuple((a * (c + D), b * (d + E), 1, 1) for c, d in holes)
        self._horizontal = (
            tuple((a * x, b * y + z.S, z.T, z.T - 1) for x, y in h10)
            + tuple((a * x + z.T, b * y, z.S - 1, z.S) for x, y in h01)
            + tuple((a * x, b * y, z.T, z.S) for x, y in h11)
        )
        # On each slab the two flags are constant. A single V grid there
        # accounts for all the corresponding free unit cells of image 00.
        xx, yy = {0, X}, {0, Y}
        for points, width, height in ((holes, D, E), (h10, 0, a), (h01, b, 0)):
            for x, y in points:
                xx.update((x, x + width))
                yy.update((y, y + height))
        assert (len(xx), len(yy)) == (29, 22)
        grids = [(x, y, w, h, b, a) for x, y, w, h in self._horizontal]
        for x, right in pairwise(sorted(xx)):
            for y, top in pairwise(sorted(yy)):
                u = 1 - sum(c <= x < c + D and d <= y < d + E for c, d in holes)
                f = sum(c <= x and d <= y < d + a for c, d in h10)
                f -= sum(c <= x and d <= y < d + E for c, d in holes)
                r = sum(d <= y and c <= x < c + b for c, d in h01)
                r -= sum(d <= y and c <= x < c + D for c, d in holes)
                assert 0 <= f <= u and 0 <= r <= u
                if u:
                    grids.append(
                        (a * x + z.T * f, b * y + z.S * r, a * (right-x), b * (top-y), a, b)
                    )
        if z.m > 5:
            grids.extend((
                (self.W, 0, z.W - self.W, z.S, b, a),
                (self.W, z.S, z.W - self.W, z.H - z.S, a, b),
            ))
        lengths = [0]
        for x, y, w, h, tw, th in grids:
            assert w % tw == h % th == 0
            lengths.append(lengths[-1] + (w // tw) * (h // th))
        assert lengths[-1] == z.n
        self.grids = tuple(grids)
        self._lengths = tuple(lengths)

    def objects(self):
        yield from self._horizontal
        yield from self._holes

    def read(self, index):
        if type(index) is not int or not 0 <= index < self.z.n:
            raise IndexError(index)
        j = _first_gt(len(self.grids), self._lengths.__getitem__, index) - 1
        x, y, w, _, tw, th = self.grids[j]
        return _tile(x, y, tw, th, w // tw, index - self._lengths[j])


def decide(A, B, a, b, n):
    """True or False if decided, else None. Raise outside the family."""
    z = Slots.parse(A, B, a, b, n)
    if n != z.n:
        return n < z.n
    return z.floor_fits


def maximum(A, B, a, b):
    """Exact optimum, or None only in an undecided case with v>=B."""
    z = Slots.parse(A, B, a, b)
    ok = z.floor_fits
    return None if ok is None else z.n - int(not ok)


def tile_at(A, B, a, b, n, rank):
    """Get one tile in original coordinates without listing the rest."""
    return Slots.parse(A, B, a, b, n).tile_at(rank, n)
