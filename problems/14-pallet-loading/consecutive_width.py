"""Consecutive count bounds near one reference width.

For s >= 64 the sampled tests and narrow lanes extend the near_width
interval to X_D, where D = floor((3s-2)/7). The original five-input
interface still uses only the bit e-1. All indices start at zero.
"""

from dataclasses import dataclass
from functools import lru_cache

import near_width as base
from track_bounds import Rectangle, check_positive, rotation_tile
from zero_width import recognize


def _ceil(x, y):
    return -(-x // y)


def _X(P, d):
    return ((d - 1) * P.a + 1 + (P.q - P.t) * P.s - P.t) // (P.q + P.s + 1)


@dataclass(frozen=True)
class Series:
    s: int
    e: int
    d: int

    def __post_init__(self):
        check_positive(self.s, self.e, self.d)
        if self.s < 64 or self.e > 2 or not 3 <= self.d <= (3 * self.s - 2) // 7 + 1:
            raise ValueError("outside the consecutive count range")

    @property
    def layout(self):
        """Early row count, early long count, budget and width saving."""
        s, e, d = self.s, self.e, self.d
        k, h = divmod(d, 3)
        P, m = s + 1, 3 * s - 1
        z = 4 * k + h * P
        v, n = 2 * s - 1 - e - d, m - z
        if h == 2:
            E = _ceil(v * (s + 3) - P * n, m)
            j = s + 1 - n * (E + P) // v
        else:
            E = max(0, _ceil(P * (v - n), n))
            j = 0
        return z, j, E, d * s - (k + 1) * P - E

    @property
    def L(self):
        return self.layout[-1]

    @property
    def X(self):
        return _X(base.Edge(self.s, self.e).plan, self.d)


@lru_cache(maxsize=64)
def _choice(A, B, a, b, code):
    data = recognize(A, B, a, b, code)
    if data is None:
        return None
    family, width, transpose, unit = data
    s, e = family.s, family.e
    if s < 64 or family.q != 2 * s - 1:
        return None
    P = family.full
    x = P.base - width
    D = (3 * s - 2) // 7
    if not s - 1 <= x <= _X(P, D):
        return None
    d = 1 + _ceil((P.q + s + 1) * x - (1 + s * e) + P.t, P.a)
    group = Series(s, e, d)
    hi = P.count - d
    if x > group.L:
        group = Series(s, e, d + 1)
    if group.L < x:
        raise ArithmeticError("insufficient width saving")
    return group, P, transpose, unit, (P.count - group.d, hi)


def bounds(A, B, a, b):
    """Attained and upper tile counts. None means outside the interval."""
    check_positive(A, B, a, b)
    for code in ("0", "1"):
        data = _choice(A, B, a, b, code)
        if data is not None:
            return data[-1]
    return base.bounds(A, B, a, b)


def verify(A, B, a, b, n, code):
    check_positive(A, B, a, b, n)
    if type(code) is not str or code not in ("0", "1"):
        return False
    data = _choice(A, B, a, b, code)
    if data is None:
        return base.verify(A, B, a, b, n, code)
    return n <= data[-1][0]


def decide(A, B, a, b, n):
    check_positive(A, B, a, b, n)
    for code in ("0", "1"):
        if verify(A, B, a, b, n, code):
            return True, code
    pair = bounds(A, B, a, b)
    if pair is not None and n > pair[1]:
        return False, None
    return None


def _address(P, group, index):
    d, s, q, a, b = group.d, P.s, P.q, P.a, P.b
    m, v = s + q, P.t - d
    count = d * (m - 1)
    if index < count:
        row, col = divmod(index, d)
        return col * a, row * b, a, b
    index -= count
    size = q * (m - 1)
    if index < d * size:
        lane, pos = divmod(index, size)
        x, y, w, h = rotation_tile(3, s, 3, a, b, q, q - 1, lane, pos)
        return d * a + x, y, w, h
    index -= d * size
    z, j, _, _ = group.layout
    step = s + 1
    X = d * (q * b - s) + (d // 3 + 1) * step
    first = v * (z * q + j)
    if index < first:
        x, y, w, h = base._packet_tile(z - j, j, a, b, q + 1, q, index)
        return X + x, y, w, h
    Y = (z - j) * a + j * b
    i = q - z + j
    x, y, w, h = base._packet_tile(i, s - j, a, b, q + 1, q, index - first)
    return X - step + x, Y + y, w, h


def lookup(A, B, a, b, n, code, index):
    if not verify(A, B, a, b, n, code):
        raise ValueError("rejected certificate")
    if type(index) is not int or not 0 <= index < n:
        raise IndexError("index outside the requested prefix")
    data = _choice(A, B, a, b, code)
    if data is None:
        return base.lookup(A, B, a, b, n, code, index)
    group, P, transpose, unit, _ = data
    x, y, w, h = _address(P, group, index)
    if transpose:
        x, y, w, h = y, x, h, w
    return Rectangle(unit * x, unit * y, unit * w, unit * h)


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("A", "B", "a", "b", "n"):
        parser.add_argument(name, type=int)
    parser.add_argument("--tile", type=int)
    args = parser.parse_args()
    raw = args.A, args.B, args.a, args.b, args.n
    answer = decide(*raw)
    if answer is None:
        print("Inconclusive")
    elif answer[0]:
        print("Yes, code", answer[1])
        if args.tile is not None:
            print(lookup(*raw, answer[1], args.tile))
    else:
        print("No, at most", bounds(*raw[:4])[1])
