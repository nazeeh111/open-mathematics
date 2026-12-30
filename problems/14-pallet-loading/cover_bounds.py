"""Short-cover threshold certificates for the five binary pallet inputs.

Coordinate queries return x, y, width and height in original units.
A missing answer is inconclusive. Verification uses only integer arithmetic.
"""

from functools import lru_cache
from math import gcd
from typing import NamedTuple


def _positive(*args):
    return all(type(z) is int and z > 0 for z in args)


def _ceil(n, q):
    return -(-n // q)


def parameters(f, s):
    if not (_positive(f, s) and 2 <= f <= s):
        raise ValueError("need 2 <= f <= s")
    k = 1 + _ceil(s, f - 1)
    return k, (k - 1) * (f - 1) - s


def exact(f, s):
    """Does the plain count give the sharp peak for every number of words?"""
    if f == 1 and _positive(f, s):
        return True
    k, e = parameters(f, s)
    return e == 0 or f * f + e * e - k * f * e <= gcd(f, e) ** 2


def second(f, s):
    """Return K,B,J for the improved rate, or None outside this branch."""
    k, e = parameters(f, s)
    if e and f > k * e:
        return k, f - 1 - e, f - k * e
    return None


def second_exact(f, s):
    """Whether the improved rate itself is attained at its boundary."""
    params = second(f, s)
    if params is None:
        return False
    k, b, j = params
    return b * b + j * j - (k + 1) * b * j <= gcd(b, j) ** 2


def second_ratio(f, s):
    """Return the smallest admissible G/D at or above J/B."""
    k, b, j = second(f, s)
    if second_exact(f, s):
        m = gcd(b, j)
        return j // m, b // m
    g, d = 1, k + 1
    while b * g < d * j:
        g, d = d, (k + 1) * d - g
    return g, d


def necessary(f, s, t):
    """Necessary peak, using both the cover count and the long residue count."""
    if not _positive(f, s, t) or f > s:
        raise ValueError("expected 1 <= f <= s and positive t")
    if f == 1:
        return t
    k, e = parameters(f, s)
    c = f * t // (k * f - e)
    if e:
        num, den = (k - 1) * e - 1, (k - 1) * f - k
        c = min(c, den * t // (k * den - num))
        if (
            (k * f - e) * c == f * t
            and not exact(f, s)
            or (k * den - num) * c == den * t
            and f > k * e
            and not second_exact(f, s)
        ):
            c -= 1
    return t - c


def ratio(f, s):
    """Largest admissible saving numerator g/d at or below e/f."""
    k, e = parameters(f, s)
    if exact(f, s):
        unit = gcd(f, e)
        return e // unit, f // unit
    g, d = 0, 1
    while f * d <= e * (k * d - g):
        g, d = d, k * d - g
    return g, d


class Block(NamedTuple):
    copies: int
    d: int
    g: int


def split(f, e, x, y):
    """Write (x,y) as multiples of two lower neighbors along the path to e/f."""
    if not (0 <= e < f and 0 <= y < x and y * f <= x * e):
        raise ValueError("expected 0 <= y/x <= e/f < 1")
    if y == 0:
        yield Block(x, 1, 0)
        return
    a, b, c, h = 1, 0, 1, 1
    while True:
        # Lower b/a, upper h/c. The determinant a*h-b*c is one.
        diff, excess = e * a - f * b, f * h - e * c
        n = diff // excess
        if not n:
            jump = (excess - 1) // diff
            c, h = c + jump * a, h + jump * b
            continue
        scale, gap = x * h - y * c, y * a - x * b
        j = _ceil(gap, scale)
        if j <= n:
            if j * scale > gap:
                yield Block(j * scale - gap, a + (j - 1) * c, b + (j - 1) * h)
            yield Block(gap - (j - 1) * scale, a + j * c, b + j * h)
            return
        a, b = a + n * c, b + n * h


def blocks(f, s, t):
    """(multiplicity, covers, deficit) for a maximal certified block prefix."""
    if not _positive(f, s, t) or f > s:
        raise ValueError("expected 1 <= f <= s and positive t")
    if f == 1:
        return
    k, e = parameters(f, s)
    g, d = ratio(f, s)
    x = t * d // (k * d - g)
    if x:
        yield from split(f, e, x, x * g // d)


@lru_cache(maxsize=1)
def _template():
    """The fixed 23-by-16 template. Coordinates in units of height 12, 13."""
    # From independent mathematical review. The lowest bit marks round zero.
    masks = (
        0x001F,
        0x001F,
        0x001F,
        0x01F0,
        0x01F0,
        0x1F00,
        0xF100,
        0x0E30,
        0x00C7,
        0x007C,
        0x001F,
        0x0F80,
        0x0EC0,
        0x0370,
        0x008F,
        0x00F8,
        0x0F80,
        0x0F80,
        0xF800,
        0xF800,
        0xF800,
        0xF800,
        0xF800,
    )
    table = []
    prev = [(0, 203, 0)]
    for mask in masks:
        y = 0
        edges = []
        lane = []
        for r in range(16):
            tall = 1 - ((mask >> r) & 1)
            top = y + 12 + tall
            offset = max(right for lo, hi, right in prev if y < hi and lo < top)
            lane.append((tall, offset))
            edges.append((y, top, offset + tall))
            y = top
        if y != 203 or max(edge[2] for edge in edges) > 17:
            raise ArithmeticError("bad short-cover template")
        prev = edges
        table.append(tuple(lane))
    return tuple(table)


class Piece(NamedTuple):
    copies: int
    d: int
    g: int
    auxiliary: bool

    def saving(self, k):
        if self.d == 0:
            return 6
        return k * self.d - self.g if self.auxiliary else self.d

    def size(self, k):
        if self.d == 0:
            return 23
        if self.auxiliary:
            return (k - 1) * ((k + 1) * self.d - self.g)
        return k * self.d - self.g


def pieces(f, s, t):
    """Blocks in the geometric layout before comparing with rotations."""
    if f == 1:
        return
    if (f, s) == (5, 11):
        full, rest = divmod(t, 42)
        if full:
            yield Piece(full, 3, 1, True)
        saving = 11 * rest // 42
        if saving >= 6:
            yield Piece(1, 0, 0, False)
            saving -= 6
        if saving:
            yield Piece(saving, 1, 0, False)
        return
    params = second(f, s)
    if params is None:
        for rep, d, g in blocks(f, s, t):
            yield Piece(rep, d, g, False)
        return
    k, b, j = params
    g, d = second_ratio(f, s)
    size = (k + 1) * d - g
    x = ((t // (k - 1) + 1) * d - 1) // size
    y = x * (d - g) // d
    if x:
        for rep, u, v in split(b, b - j, x, y):
            if not v:
                yield Piece(rep * (k - 1), 1, 0, False)
            else:
                yield Piece(rep, u, u - v, True)
    rest = t - (k - 1) * (k * x + y)
    if rest >= k:
        yield Piece(rest // k, 1, 0, False)


@lru_cache(maxsize=32)
def _second_reader(k, f, s, d, g):
    from cover_second import SecondReader

    return SecondReader(k, f, s, d, g)


def _rotation(f, s):
    """M,L for rotations of A^f B^s, with capacity 1+M/L."""
    r = f - 1
    if not r:
        return 0, 1
    q = s + 1
    h = gcd(r, q)
    length = q // h if h > 1 else -pow(r, -1, q) % q
    return _ceil(length * r, q), length


@lru_cache(maxsize=32)
def _reader(k, f, s, d, g):
    from cover_index import ShortReader

    return ShortReader(k, f, s, d, g)


class Plan(NamedTuple):
    """The two tile sides are read from the original input for the bit encoding."""

    f: int
    s: int
    t: int
    p: int
    q: int
    a: int
    b: int
    transpose: bool = False

    def valid(self):
        return (
            len(self) == 8
            and _positive(*self[:7])
            and type(self.transpose) is bool
            and self.f <= self.s
            and 0 < self.s * (self.b - self.a) < self.a
            and self.p > self.q
        )

    @property
    def height(self):
        return self.f * self.a + self.s * self.b

    @property
    def count(self):
        return (self.f * self.q + self.s * self.p) * self.t

    @property
    def delta(self):
        return self.p * self.a - self.q * self.b

    @property
    def base(self):
        return self.t * min(self.p * self.a, self.q * self.b)

    @property
    def lower_cost(self):
        if self.delta <= 0:
            return _ceil(self.t * self.f, self.f + self.s)
        return necessary(self.f, self.s, self.t)

    @property
    def block_cost(self):
        if self.f == 1:
            return self.t
        k, _ = parameters(self.f, self.s)
        return self.t - sum(
            b.copies * b.saving(k) for b in pieces(self.f, self.s, self.t)
        )

    @property
    def cycle_cost(self):
        m, length = _rotation(self.f, self.s)
        return _ceil(self.t * length, m + length)

    @property
    def upper_cost(self):
        if self.delta <= 0:
            return self.lower_cost
        return min(self.block_cost, self.cycle_cost)

    @property
    def lower(self):
        if (
            not self.valid()
            or gcd(self.p, self.q) != 1
            or self.p * (self.f - 1) >= self.q * self.f
        ):
            raise ValueError("outside the next-row hypotheses")
        if self.delta:
            a = self.b if self.delta > 0 else self.a
            p, q = (self.p, self.q) if self.delta > 0 else (self.q, self.p)
            inc = abs(self.delta)
            if p <= 1 or p * self.lower_cost * inc > a + pow(q, -1, p) * inc:
                raise ValueError("next row may already fit")
        return self.base + self.lower_cost * abs(self.delta)

    @property
    def upper(self):
        return self.base + self.upper_cost * abs(self.delta)

    @property
    def minimum(self):
        try:
            return self.upper if self.lower == self.upper else None
        except ValueError:
            return None

    def _runs(self, left, index, groups):
        bottom = 0
        for short, size, off in groups:
            w, h, n = (self.b, self.a, self.q) if short else (self.a, self.b, self.p)
            if index < size * n:
                r, j = divmod(index, n)
                return left + off * abs(self.delta) + j * w, bottom + r * h, w, h
            index -= size * n
            bottom += size * h
        raise ArithmeticError("bad lane")

    def _short_wide(self, lane, index):
        z, j = divmod(lane * self.f, self.s + self.f)
        if j <= self.s:
            runs = ((False, j, z + 1), (True, self.f, z), (False, self.s - j, z))
        else:
            tail = self.s + self.f - j
            runs = (
                (True, self.f - tail, z + 1),
                (False, self.s, z + 1),
                (True, tail, z),
            )
        return self._runs(lane * self.p * self.a, index, runs)

    def _long_wide(self, lane, index):
        f, s = self.f, self.s
        if self.cycle_cost < self.block_cost:
            m, length = _rotation(f, s)
            z = ((lane + 1) * length - 1) // (length + m)
            step = lane - z - z * m // length
            tail = ((z % length) * (f - 1)) % (s + 1)
            if step == 0 and tail:
                runs = ((False, s - tail, z), (True, f, z), (False, tail, z - 1))
            else:
                head = (s + 1) * step - tail
                runs = ((True, head, z + 1), (False, s, z), (True, f - head, z))
            return self._runs(lane * self.q * self.b, index, runs)
        right, shift = self.p * self.a, 0
        if f >= 2:
            k, _ = parameters(f, s)
            for part in pieces(f, s, self.t):
                rep, d, g, auxiliary = part
                size = part.size(k)
                width = size * right - part.saving(k) * self.delta
                if lane >= rep * size:
                    lane -= rep * size
                    shift += rep * width
                    continue
                copy, i = divmod(lane, size)
                shift += copy * width
                if not d:
                    return self._runs(
                        shift + i * self.q * self.b,
                        index,
                        ((not wide, 1, off) for wide, off in _template()[i]),
                    )
                if auxiliary:
                    n = f * self.q + s * self.p
                    x, y, w, h = _second_reader(k, f, s, d, g).tile(
                        self.a, self.b, self.p, self.q, i * n + index
                    )
                    return shift + x, y, w, h
                if g:
                    x, y, w, h = _reader(k, f, s, d, g).tile(
                        self.a, self.b, self.p, self.q, i, index
                    )
                    return shift + x, y, w, h
                head = min(i * (f - 1), s)
                runs = ((False, head, -1), (True, f, 0), (False, s - head, 0))
                return self._runs(shift + i * right, index, runs)
        return self._runs(shift + lane * right, index, ((True, f, 0), (False, s, 0)))

    def tile(self, rank):
        """Return the original coordinates of any rank, starting at zero."""
        if not self.valid():
            raise ValueError("invalid cover plan")
        if type(rank) is not int or not 0 <= rank < self.count:
            raise IndexError("invalid tile rank")
        i, j = divmod(rank, self.f * self.q + self.s * self.p)
        read = self._short_wide if self.delta <= 0 else self._long_wide
        x, y, w, h = read(i, j)
        return (y, x, h, w) if self.transpose else (x, y, w, h)


def verify(A, B, a, b, n, plan):
    """Positive certificate check. The geometric query modules are not loaded."""
    if not _positive(A, B, a, b, n) or type(plan) is not Plan or not plan.valid():
        return False
    if plan.transpose:
        A, B = B, A
    return (
        (plan.a, plan.b) == tuple(sorted((a, b)))
        and plan.height <= B
        and plan.count >= n
        and plan.upper <= A
    )


def encode(A, B, a, b, n, plan):
    if not verify(A, B, a, b, n, plan):
        raise ValueError("invalid five-input certificate")
    bits = max(A, B, a, b, n).bit_length()
    return str(int(plan.transpose)) + "".join(format(z, f"0{bits}b") for z in plan[:5])


def read(A, B, a, b, n, code):
    if not _positive(A, B, a, b, n):
        return None
    bits = max(A, B, a, b, n).bit_length()
    if type(code) is not str or len(code) != 1 + 5 * bits or set(code) - {"0", "1"}:
        return None
    nums = (int(code[i : i + bits], 2) for i in range(1, len(code), bits))
    plan = Plan(*nums, min(a, b), max(a, b), code[0] == "1")
    return plan if verify(A, B, a, b, n, plan) else None


def thresholds(A, B, a, b, n):
    """Recover candidate descriptors for both wall orders. Units are unchanged."""
    if not _positive(A, B, a, b, n):
        raise ValueError("five positive integers are required")
    a, b = sorted((a, b))
    if a == b:
        return ()
    out = []
    for transpose, H in ((False, B), (True, A)):
        m, r = divmod(H, a)
        s = r // (b - a)
        f = m - s
        if not 1 <= f <= s:
            continue
        height = f * a + s * b
        x = n * a // height
        y = n * b // height
        for i, j in ((x, (n - f * x) // s), ((n - s * y) // f, y)):
            if not 0 < i < j or i * f + j * s != n or (f - 1) * j >= f * i:
                continue
            t = gcd(i, j)
            plan = Plan(f, s, t, j // t, i // t, a, b, transpose)
            try:
                _ = plan.lower
            except ValueError:
                continue
            if plan not in out:
                out.append(plan)
    return tuple(out)


class Decision(NamedTuple):
    fits: bool
    witness: Plan | None
    upper: int | None


def decide(A, B, a, b, n):
    """Return Decision or None on an unmatched request or a remaining interval."""
    for plan in thresholds(A, B, a, b, n):
        width = B if plan.transpose else A
        if width < plan.lower:
            return Decision(False, None, n - 1)
        if width >= plan.upper:
            return Decision(True, plan, None)
    return None
