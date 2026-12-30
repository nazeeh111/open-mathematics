"""Two changes of optimum for congruent rectangles at a multiple of b.

The code for a YES is a single bit identifying one of two nearby counts.
For positive binary data decide returns (bool,code) or None if the
bounds are inconclusive. A certified code has direct access by lookup.
"""

from dataclasses import dataclass
from functools import lru_cache
from math import gcd

from track_bounds import Plan, Rectangle, check_positive, rotation, rotation_tile
from track_stretch import tile as plan_tile


def range_e(s, q):
    """Inclusive interval of values of e, or None outside the family."""
    check_positive(s, q)
    if s < 5:
        return None
    c, r = divmod(q, s + 1)
    if not 1 <= c <= s - 2 or r < 2:
        return None
    if c > 1:
        return c, c
    R0 = (s - 2) // (q - s - 1) + 1
    R1 = (s - 3) // (q - s - 1) + 1
    hi = min(q - s - 2, (q * R0 - 2) // (s + R0), (q * R1 + s - 2) // (s + R1))
    return 1, hi


@dataclass(frozen=True)
class Family:
    s: int
    q: int
    e: int

    def __post_init__(self):
        check_positive(self.s, self.q, self.e)
        valid = range_e(self.s, self.q)
        if valid is None or not valid[0] <= self.e <= valid[1]:
            raise ValueError("outside the parameter range")

    @property
    def full(self):
        s, q = self.s, self.q
        a = q * s + 1
        c, r = divmod(q, s + 1)
        return Plan(c + 2, s, s + 1 - r, q - self.e, a, a + s, q + 1, q)

    @property
    def tail(self):
        P = self.full
        return Plan(P.k, P.s, P.h, P.t - 2, P.a, P.b, P.p, P.q)

    @property
    def special(self):
        return (self.s, self.q, self.e) == (11, 21, 2)

    @property
    def onset(self):
        P = self.full
        return 7 if self.special else min(P.layered, P.rotated)

    @property
    def ordinary(self):
        Q = self.tail
        return min(Q.layered, Q.rotated)

    @property
    def middle(self):
        # Two aligned ends surrounding a wider middle.
        s = self.s
        if self.q != 2 * s - 1 or s < 7:
            return None
        j = (s + 13) // 6
        head = s + 1 - j
        k = 1 + (head + j) // (j + 1)
        h = (k - 1) * (j + 1) - head
        M, n = rotation(k, j, h)
        slots = (k - 1) * n + M
        E = (self.tail.t * n + slots - 1) // slots
        return E, j, k, h

    @property
    def shifted(self):
        return self.middle is not None and self.middle[0] < self.ordinary

    @property
    def left(self):
        # This is a sufficient width for N-2, not necessarily the minimum.
        cost = self.middle[0] if self.shifted else self.ordinary
        return self.full.base - self.s + 1 + cost

    @property
    def right(self):
        return self.full.base + self.s

    def bounds(self, W):
        """Return the attained count and an upper bound (None when absent)."""
        P = self.full
        if W <= P.base:
            return P.count - 2 if W >= self.left else 0, P.count - 2
        lo = P.count - int(W < P.base + self.onset)
        hi = P.count - int(W < P.base + P.necessary) if W <= self.right else None
        return lo, hi


def _first(grids, index):
    for x, y, w, h, cols, rows in grids:
        if index < cols * rows:
            r, c = divmod(index, cols)
            return Rectangle(x + w * c, y + h * r, w, h), 0
        index -= cols * rows
    return None, index


def _minus_two(F, index):
    P = F.full
    a, b, s, f, q = P.a, P.b, P.s, P.f, P.q
    left = (q - 1) * b
    right = (q + 2) * a
    J = left + right
    if F.shifted:
        grids = (
            (0, 0, a, b, q + 2, s),
            (right, 0, b, a, q - 1, s + 1),
            (left + 2 * a, (s + 1) * a, b, a, q - 1, f - s - 1),
            (0, s * b, b, a, q - 1, f),
            (left, s * b, a, b, 2, f - s - 1),
            (left, f * a, a, b, q + 2, s),
        )
        box, j = _first(grids, index)
        if box is not None:
            return box
        return _shifted_tail(F, j, J)
    grids = (
        (0, 0, a, b, q + 2, s),
        (right, 0, b, a, q - 1, f),
        (0, s * b, b, a, q - 1, f),
        (left, s * b, a, b, 2, f - s - 1),
        (left, f * a, a, b, q + 2, s),
    )
    box, j = _first(grids, index)
    if box is not None:
        return box
    x, y, w, h = plan_tile(F.tail, j)
    return Rectangle(J + x, y, w, h)


def _shifted_tail(F, index, J):
    P = F.full
    a, b, p, q, s = P.a, P.b, P.p, P.q, P.s
    U = q * b
    _, j, k, h = F.middle
    head = s + 1 - j
    m = 2 * j - 3
    n = s - 2 * j
    short_box = head * q + j * p
    end_size = (P.t - 2) * short_box
    Y = head * a + j * b
    if index < 2 * end_size:
        side, idx = divmod(index, end_size)
        lane, loc = divmod(idx, short_box)
        x, y, w, z = rotation_tile(k, j, h, a, b, p, q, lane, loc)
        return Rectangle(J + x, y + side * (P.height - Y), w, z)
    lane, loc = divmod(index - 2 * end_size, m * q + n * p)
    group, i = divmod(lane, 3)
    x0 = J - s - 1 + group * (3 * U + 2) + i * U
    y = Y
    runs = (
        ((True, n, 0), (False, m, 0)),
        ((True, n // 2, 1), (False, m, 1), (True, n - n // 2, 0)),
        ((False, m, 2), (True, n, 1)),
    )[i]
    for long, rows, off in runs:
        w, z, cols = (a, b, p) if long else (b, a, q)
        if loc < cols * rows:
            row, col = divmod(loc, cols)
            return Rectangle(x0 + off + col * w, y + row * z, w, z)
        y += rows * z
        loc -= rows * cols
    raise ArithmeticError("invalid address")


def _minus_one(F, index):
    P = F.full
    a, b, s, f, p, q = P.a, P.b, P.s, P.f, P.p, P.q
    U = q * b
    L = s + 1
    J = 2 * U + 1
    top = f - L
    grids = (
        (0, 0, b, a, q, L),
        (0, L * a, a, b, p, s),
        (1, L * a + s * b, b, a, q, top),
        (U, 0, a, b, p, s),
        (U + 1, s * b, b, a, q - 1, f),
        (J - b, s * b, a, b, 1, f - 1),
        (J, 0, b, a, (P.t - 2) * q, L),
    )
    box, j = _first(grids, index)
    if box is not None:
        return box
    lane, loc = divmod(j, top * q + s * p)
    x, y, w, z = rotation_tile(P.k - 1, s, P.h, a, b, p, q, lane, loc)
    return Rectangle(J - s + x, L * a + y, w, z)


# The 19-lane schedule in the paper comes from general_lanes.Schedule(21,11,19).
_RUNS = (
    "11B0 21A0",
    "12A1 11B0 9A0",
    "11B1 12A1 9A0",
    "11B2 12A1 9A0",
    "12A3 3B1 9A1 8B0",
    "12A3 3B2 8B1 9A1",
    "6B3 9A3 5B2 3A2 9A1",
    "6B4 5B3 9A3 3A2 9A1",
    "7A5 5A4 9A3 3B2 8B1",
    "7A5 5A4 3B3 9A3 8B2",
    "7A5 6B4 2A4 5B3 12A3",
    "8B5 5A5 3B4 4A4 12A3",
    "9A6 8A5 4A4 11B3",
    "9A6 8A5 11B4 4A4",
    "9A6 11B5 8A5 4A4",
    "11B6 9A6 8A5 4A4",
    "12A7 9A6 8B5 3B4",
    "12A7 8B6 9A6 3B5",
    "21A7 11B6",
)


def _small(index):
    lane, index = divmod(index, 21 * 21 + 11 * 22)
    y = 0
    for rec in _RUNS[lane].split():
        count = int(rec[:-2])
        off = int(rec[-1])
        w, h, cols = (232, 243, 22) if rec[-2] == "B" else (243, 232, 21)
        if index < cols * count:
            r, c = divmod(index, cols)
            return Rectangle(lane * 21 * 243 + off + w * c, y + r * h, w, h)
        index -= cols * count
        y += count * h
    raise ArithmeticError("invalid address")


@lru_cache(maxsize=32)
def _recognized(A, B, a, b, code):
    unit = gcd(a, b)
    a, b = sorted((a // unit, b // unit))
    s = b - a
    if s < 5:
        return None
    q, r = divmod(a - 1, s)
    if r or not q:
        return None
    valid = range_e(s, q)
    if valid is None:
        return None
    H = q * a + s * b
    if B // unit == H:
        W, transpose = A // unit, False
    elif A // unit == H:
        W, transpose = B // unit, True
    else:
        return None
    lo, hi = valid
    if lo == hi:
        if code == "1":
            return None
        e = lo
    else:
        upper = min(q - lo, max(q - hi + 1, -((s - W) // (q * b))))
        e = q - upper + int(code)
    return Family(s, q, e), W, transpose, unit


def recognize(A, B, a, b, code):
    """Recover one of the nearby members using the indicated bit."""
    check_positive(A, B, a, b)
    if type(code) is not str or code not in ("0", "1"):
        return None
    return _recognized(A, B, a, b, code)


def bounds(A, B, a, b):
    """Best of the two compatible bounds. A missing upper bound is None."""
    lo, hi = 0, None
    any_match = False
    for code in ("0", "1"):
        z = recognize(A, B, a, b, code)
        if z is None:
            continue
        any_match = True
        F, W, _, _ = z
        lower, upper = F.bounds(W)
        lo = max(lo, lower)
        if upper is not None:
            hi = upper if hi is None else min(hi, upper)
    return (lo, hi) if any_match else None


def verify(A, B, a, b, n, code):
    check_positive(A, B, a, b, n)
    z = recognize(A, B, a, b, code)
    if z is None:
        return False
    F, W, _, _ = z
    return n <= F.bounds(W)[0]


def decide(A, B, a, b, n):
    check_positive(A, B, a, b, n)
    for code in ("1", "0"):
        if verify(A, B, a, b, n, code):
            return True, code
    z = bounds(A, B, a, b)
    if z is not None and z[1] is not None and n > z[1]:
        return False, None
    return None


def lookup(A, B, a, b, n, code, index):
    if not verify(A, B, a, b, n, code):
        raise ValueError("rejected certificate")
    if type(index) is not int or not 0 <= index < n:
        raise IndexError("index out of range")
    F, W, swap, unit = recognize(A, B, a, b, code)
    P = F.full
    if W <= P.base:
        box = _minus_two(F, index)
    elif W < P.base + F.onset:
        box = _minus_one(F, index)
    elif F.special:
        box = _small(index)
    else:
        box = plan_tile(P, index)
    x, y, w, h = box
    if swap:
        x, y, w, h = y, x, h, w
    return Rectangle(unit * x, unit * y, unit * w, unit * h)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    for k in ("A", "B", "a", "b", "n"):
        parser.add_argument(k, type=int)
    parser.add_argument("--tile", type=int)
    args = parser.parse_args()
    raw = args.A, args.B, args.a, args.b, args.n
    ans = decide(*raw)
    if ans is None:
        print("Inconclusive")
    elif ans[0]:
        print("Yes, code", ans[1])
        if args.tile is not None:
            print(lookup(*raw, ans[1], args.tile))
    else:
        print("No, at most", bounds(*raw[:4])[1])
