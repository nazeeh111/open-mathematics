"""The unrounded profile bound and its equality cases.

All public entry points use the four or five original positive integers.
A result reports whether any fractional layout attains the real bound.
When equality holds, result.packing.tile(i) locates an actual tile, indexed
from zero.  The algorithms use integer or rational arithmetic throughout.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import gcd

from three import floor_hull

Box = tuple[int, int, int, int]
Grid = tuple[int, int, int, int, int, int]


def _check(ok):
    if not ok:
        raise ArithmeticError("profile invariant failed")


def _positive(*nums):
    if not all(type(n) is int and n > 0 for n in nums):
        raise ValueError("positive integers required")


@dataclass(frozen=True)
class Board:
    W: int
    H: int
    a: int
    b: int
    scale: int


@dataclass(frozen=True)
class Price:
    """Inequality x*k + y*l <= z and an originating profile normal."""

    x: int
    y: int
    z: int
    row: bool
    first: int
    second: int
    cap: int

    def tight(self, k, l):
        return self.x * k + self.y * l == self.z


@dataclass(frozen=True)
class Blocks:
    """A constant list of grids, in original units."""

    grids: tuple[Grid, ...]

    @property
    def count(self):
        return sum(c * r for x, y, w, h, c, r in self.grids)

    def tile(self, index: int) -> Box:
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        for x, y, w, h, c, r in self.grids:
            if index < c * r:
                return x + (index % c) * w, y + (index // c) * h, w, h
            index -= c * r
        raise ArithmeticError("grid index")


@dataclass(frozen=True)
class Array:
    """d by e rectangular array with X type A cells per row."""

    a: int
    b: int
    p: int
    q: int
    r: int
    s: int
    d: int
    e: int
    X: int

    @property
    def per_row(self):
        return self.X * self.p * self.s + (self.d - self.X) * self.q * self.r

    @property
    def count(self):
        return self.per_row * self.e

    def tile(self, index: int) -> Box:
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        a, b, p, q, r, s = self.a, self.b, self.p, self.q, self.r, self.s
        j, within = divmod(index, self.per_row)

        def number(h):
            return self.X * h // self.d

        def prefix(h):
            n = number(h + j) - number(j)
            return p * s * n + q * r * (h - n)

        lo, hi = 0, self.d
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if prefix(mid) <= within:
                lo = mid
            else:
                hi = mid
        i = lo
        x = i * q * b + (p * a - q * b) * (number(i + j) - number(j))
        y = j * s * b + (r * a - s * b) * (j - number(i + j) + number(i))
        if number(i + j + 1) > number(i + j):
            w, h, c = a, b, p
        else:
            w, h, c = b, a, q
        v, u = divmod(within - prefix(i), c)
        return x + u * w, y + v * h, w, h


@dataclass(frozen=True)
class Result:
    """The recorded split optimizes the relaxation; in a tiling it can vary."""

    board: Board
    value: Fraction
    split: tuple[Fraction, Fraction]
    reason: str
    packing: Blocks | Array | None

    @property
    def sharp(self):
        return self.packing is not None

    @property
    def upper(self):
        """Integer upper bound, including the strict inequality upon a miss."""
        v = self.value
        return (v.numerator - int(not self.sharp)) // v.denominator


def _hull(D, a, b):
    return floor_hull(-a, D, b, D // a)


def _compact(D, a, b):
    return max(i * a + j * b for i, j in _hull(D, a, b))


def normalized(W, H, a, b):
    _positive(W, H, a, b)
    g = gcd(a, b)
    a, b = a // g, b // g
    return Board(_compact(W // g, a, b), _compact(H // g, a, b), a, b, g)


def _normals(D, a, b):
    points = _hull(D, a, b)
    yield 1, 0, D // a
    yield 0, 1, D // b
    for (i, j), (k, l) in zip(points, points[1:]):
        g = gcd(j - l, k - i)
        q, p = (j - l) // g, (k - i) // g
        if q and p:
            yield q, p, q * i + p * j


def prices(board):
    W, H, a, b = board.W, board.H, board.a, board.b
    for q, p, M in _normals(W, a, b):
        yield Price(q * b, p * a, M * H, True, q, p, M)
    for r, s, N in _normals(H, b, a):
        yield Price(r * a, s * b, N * W, False, r, s, N)


def _optimize(bounds):
    """Minimize max((x-y)t/z + y/z) for t in [0,1] by its upper envelope."""
    points = {}
    for f in bounds:
        m, t = Fraction(f.x - f.y, f.z), Fraction(f.y, f.z)
        points[m] = max(points.get(m, 0), t)
    stack = []
    for m, t in sorted(points.items()):
        while stack:
            a, b, x = stack[-1]
            stop = (b - t) / (m - a)
            if x is None or stop > x:
                break
            stack.pop()
        stack.append((m, t, stop if stack else None))
    theta = Fraction(1)
    for slope, _, start in stack:
        if slope >= 0:
            theta = max(Fraction(0), min(Fraction(1), start or 0))
            break
    score = max(m * theta + t for m, t, start in stack)
    optimum = 1 / score
    k = optimum * theta
    return optimum, k, optimum - k


def optimum(board):
    """Return (R,k,l), with A of width a, B of width b."""
    W, H, a, b = board.W, board.H, board.a, board.b

    def pure(w, h):
        return min(Fraction(H * (W // w), h), Fraction(W * (H // h), w))

    if a == b or W < b or H < a:
        c = pure(a, b)
        return c, c, Fraction(0)
    if W < a or H < b:
        c = pure(b, a)
        return c, Fraction(0), c
    return _optimize(tuple(prices(board)))


def _pair(X, u, v):
    j = (X * pow(v, -1, u)) % u
    i = (X - j * v) // u
    _check(i >= 0 and j >= 0 and i * u + j * v == X)
    return i, j


def _area(W, H, a, b):
    """Full tiling if possible. Lengths are coprime, walls are compact."""
    if W % a == H % b == 0:
        return ((0, 0, a, b, W // a, H // b),)
    if W % b == H % a == 0:
        return ((0, 0, b, a, W // b, H // a),)
    if W % (a * b) == 0:
        i, j = _pair(H, a, b)
        return ((0, 0, b, a, W // b, i), (0, i * a, a, b, W // a, j))
    if H % (a * b) == 0:
        i, j = _pair(W, a, b)
        return ((0, 0, a, b, i, H // b), (i * a, 0, b, a, j, H // a))
    return None


def _active(board, k, l):
    row = col = None
    for f in prices(board):
        if not f.tight(k, l):
            continue
        _check(f.x != f.y)
        if f.row:
            row = f
        else:
            col = f
    _check(row and col and (row.x - row.y) * (col.x - col.y) < 0)
    return row, col


def _blocks(raw, scale, transpose=False):
    out = []
    for x, y, w, h, c, r in raw:
        if not c or not r:
            continue
        if transpose:
            x, y, w, h, c, r = y, x, h, w, r, c
        out.append((x * scale, y * scale, w * scale, h * scale, c, r))
    return Blocks(tuple(out))


def _mixed(board, k, l):
    row, col = _active(board, k, l)
    W, H, a, b, g = board.W, board.H, board.a, board.b, board.scale
    q, p, M = row.first, row.second, row.cap
    r, s, N = col.first, col.second, col.cap
    if q * b > p * a:
        a, b, k, l = b, a, l, k
        q, p, r, s = p, q, s, r
    _check(q * b < p * a and r * a > s * b)
    if q * r * k + p * s * l != M * N:
        return "price area mismatch", None
    if not q or not s:
        transpose = bool(q)
        if transpose:
            W, H, k, l = H, W, l, k
            q, p, M, r, s, N = s, r, N, p, q, M
        _check(q == 0 and p == 1 and r and s)
        if (W - M * b) % a or N % r or N % s:
            return "incomplete columns", None
        I = (W - M * b) // a
        _check(H == N // s * a and I * (N // r) == k and M * (N // s) == l)
        grids = ((0, 0, b, a, M, N // s), (M * b, 0, a, b, I, N // r))
        return "two grids", _blocks(grids, g, transpose)
    if M % (p * q) or N % (r * s):
        return "incomplete price intervals", None
    d, e = M // (p * q), N // (r * s)
    z = Fraction(k, p * s * d * e)
    if (z * gcd(d, e)).denominator > 1:
        return "nonintegral row or column count", None
    X, U = int(z * d), int(z * e)
    _check(0 < X < d and 0 < U < e)
    _check(p * a * X + q * b * (d - X) == W and s * b * U + r * a * (e - U) == H)
    _check(k == p * s * d * U and l == q * r * e * (d - X))
    return "array", Array(g * a, g * b, p, q, r, s, d, e, X)


def analyze(W, H, a, b):
    """Test exact attainment, returning an actual packing whenever attained."""
    board = normalized(W, H, a, b)
    W, H, a, b, g = board.W, board.H, board.a, board.b, board.scale
    value, k, l = optimum(board)
    if not value:
        reason, packing = "empty", Blocks(())
    elif value * a * b == W * H:
        raw = _area(W, H, a, b)
        if raw is None:
            reason, packing = "no tiling", None
        else:
            reason, packing = "tiling", _blocks(raw, g)
    elif not k or not l:
        if not k:
            a, b = b, a
        if (W // a) * (H // b) != value:
            reason, packing = "one orientation is insufficient", None
        else:
            raw = ((0, 0, a, b, W // a, H // b),)
            reason, packing = "one grid", _blocks(raw, g)
    else:
        reason, packing = _mixed(board, k, l)
    if packing is not None:
        _check(packing.count == value)
    return Result(board, value, (k, l), reason, packing)


def decide(W, H, a, b, n):
    """Exact decision when the bound is attained; None outside the tests."""
    _positive(n)
    result = analyze(W, H, a, b)
    if n > result.upper:
        return False
    if result.sharp:
        return True
    q = result.board
    grid = max((q.W // w) * (q.H // h) for w, h in ((q.a, q.b), (q.b, q.a)))
    return True if n <= grid else None
