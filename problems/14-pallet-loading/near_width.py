"""Four consecutive optima near a multiple of the long tile side.

bounds returns (attained count, upper bound) on the stated intervals.
decide returns (answer, certificate) or None if the tests are inconclusive.
The literal bit identifies the interval and is determined by the inputs.
All addresses refer to one ordered packing with indices starting at zero.
"""

from dataclasses import dataclass
from functools import cached_property, lru_cache

from track_bounds import Rectangle, check_positive, rotation_tile
from zero_width import Family, recognize
from zero_width import lookup as old_lookup


def _ce(n, d):
    return -(-n // d)


@dataclass(frozen=True)
class Edge:
    s: int
    e: int

    def __post_init__(self):
        check_positive(self.s, self.e)
        if self.s < 5 or self.e > 2:
            raise ValueError("need s >= 5 and e in {1, 2}")

    @property
    def q(self):
        return 2 * self.s - 1

    @property
    def family(self):
        return Family(self.s, self.q, self.e)

    @cached_property
    def plan(self):
        return self.family.full

    @property
    def X(self):
        """Largest saving that the sampling bound still permits for N-2."""
        s, e = self.s, self.e
        return (2 * s * s + (e - 3) * s + e + 3) // (3 * s)

    @property
    def groups(self):
        s, v = self.s, self.q - self.e - 2
        r = min(s + 1, v)
        h = 4 if s >= 17 else 0
        return r, h, v - r - h

    @property
    def L(self):
        """Saving attained for N-2."""
        s = self.s
        _, h, n = self.groups
        return s - 3 - int(h > 0) - _ce((s + 1) * n, 3 * s - 1)

    def bounds(self, width):
        f = self.family
        p = f.full
        x = p.base - width
        if not -self.s <= x <= self.s - 2:
            return None
        if x < 0:
            return f.bounds(width)
        n = p.count - 2
        return n - int(x > self.L), n - int(x > self.X)


def _grids(s, d, a, b):
    """First the d vertical columns, then the d narrower lanes."""
    q = 2 * s - 1
    C, L, step = (q - 1) * b, s + 1, s + 1
    X = d * a
    yield 0, 0, a, b, d, q + s - 1
    yield X, 0, a, b, q, s
    yield X, s * b, b, a, q - 1, q
    X += C
    yield X + step, 0, b, a, q - 1, L
    yield X, L * a, a, b, q, s
    yield X, L * a + s * b, b, a, q - 1, q - L
    if d == 3:
        X += C
        yield X + step, 0, b, a, q - 1, q
        yield X + step, q * a, a, b, q, 3
        yield X, q * a + 3 * b, a, b, q, s - 3


def _two(edge, a, b):
    """(x, y, lanes, shorts, longs), one rectangle of lanes at a time."""
    s, q = edge.s, edge.q
    r, h, n = edge.groups
    U = q * b
    X = 2 * U - s + 1
    yield X, 0, r, q, 3
    yield X - s - 1, q * a + 3 * b, r, 0, s - 3
    X += r * U + 2
    if h:
        j = _ce(s + 13, 4)
        shorts = 2 * s + 2 - j
        yield X, 0, h, shorts, j
        yield X - 2, shorts * a + j * b, h, j - 3, s - j
        X += h * U + 1
    if n:
        yield X, 0, n, q, s


def _three(edge, a, b):
    s, q = edge.s, edge.q
    v = q - edge.e - 3
    j = int(s >= 6)
    x, y = s - 2 + j, s - j
    X = 3 * q * b - 2 * s + 1
    Y = x * a + y * b
    yield X, 0, v, x, y
    yield X + s + 1, Y, v, 4, 0
    yield X, Y + 4 * a, v, s - 3 - j, j


def _packet_tile(x, y, a, b, p, q, index):
    lane, local = divmod(index, x * q + y * p)
    if not x:
        row, col = divmod(local, p)
        return lane * p * a + col * a, row * b, a, b
    if not y:
        row, col = divmod(local, q)
        return lane * q * b + col * b, row * a, b, a
    K = 1 + _ce(x, y + 1)
    h = (K - 1) * (y + 1) - x
    return rotation_tile(K, y, h, a, b, p, q, lane, local)


def _address(edge, d, index):
    P = edge.plan
    a, b, p, q = P.a, P.b, P.p, P.q
    for X, Y, w, h, cols, rows in _grids(edge.s, d, a, b):
        if index < cols * rows:
            r, c = divmod(index, cols)
            return X + c * w, Y + r * h, w, h
        index -= cols * rows
    pieces = _two if d == 2 else _three
    for X, Y, lanes, x, y in pieces(edge, a, b):
        size = lanes * (x * q + y * p)
        if index < size:
            u, v, w, h = _packet_tile(x, y, a, b, p, q, index)
            return X + u, Y + v, w, h
        index -= size
    raise ArithmeticError("address outside the construction")


@lru_cache(maxsize=64)
def _choice(A, B, a, b, code):
    data = recognize(A, B, a, b, code)
    if data is None:
        return None
    f, width, swapped, unit = data
    if f.q != 2 * f.s - 1:
        return None
    edge = Edge(f.s, f.e)
    bound = edge.bounds(width)
    if bound is None:
        return None
    return edge, width, swapped, unit, bound


def bounds(A, B, a, b):
    """Return lower and upper counts, or None outside both intervals."""
    check_positive(A, B, a, b)
    for code in ("0", "1"):
        data = _choice(A, B, a, b, code)
        if data is not None:
            return data[-1]
    return None


def verify(A, B, a, b, n, code):
    check_positive(A, B, a, b, n)
    if type(code) is not str or code not in ("0", "1"):
        return False
    data = _choice(A, B, a, b, code)
    return data is not None and n <= data[-1][0]


def decide(A, B, a, b, n):
    check_positive(A, B, a, b, n)
    for code in ("0", "1"):
        if verify(A, B, a, b, n, code):
            return True, code
    result = bounds(A, B, a, b)
    if result is not None and n > result[1]:
        return False, None
    return None


def lookup(A, B, a, b, n, code, index):
    if not verify(A, B, a, b, n, code):
        raise ValueError("rejected certificate")
    if type(index) is not int or not 0 <= index < n:
        raise IndexError("index outside the requested prefix")
    edge, W, swapped, unit, (lo, _) = _choice(A, B, a, b, code)
    P = edge.plan
    if W > P.base:
        return old_lookup(A, B, a, b, n, code, index)
    x, y, w, h = _address(edge, P.count - lo, index)
    if swapped:
        x, y, w, h = y, x, h, w
    return Rectangle(x * unit, y * unit, w * unit, h * unit)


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
