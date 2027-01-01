"""Optimal fractional faces for pallets with one A array per row and column.

A has width a and height b. Matrices are tuples of nonnegative integer
rows with a common denominator. Row zero is the bottom row. An array
represents a rectangular grid, assigning its numerator to every member.
The price test uses three.floor_hull, in the same problem directory.
"""

from dataclasses import dataclass
from itertools import product
from math import gcd

from three import floor_hull


def _require(condition, message):
    if not condition:
        raise ValueError(message)


def _integer(n):
    return type(n) is int and n > 0


def _capacity(length, a, b, q, p):
    return max(q * i + p * j for i, j in floor_hull(-a, length, b, length // a))


@dataclass(frozen=True)
class Family:
    h: int
    a: int
    b: int
    q: int = 1
    p: int = 1
    r: int = 1
    s: int = 1

    def __post_init__(self):
        h, a, b, q, p, r, s = self.h, self.a, self.b, self.q, self.p, self.r, self.s
        _require(
            all(_integer(t) for t in (h, a, b, q, p, r, s)) and h >= 2,
            "positive integers with order at least two required",
        )
        _require(gcd(p, q) == gcd(r, s) == 1, "nonprimitive prices")
        _require(self.dx > 0 and self.dy > 0, "wrong price preferences")
        _require(_capacity(self.W, a, b, q, p) == h * p * q, "row price fails")
        _require(_capacity(self.H, b, a, r, s) == h * r * s, "column price fails")

    @property
    def D(self):
        return self.q * self.b

    @property
    def L(self):
        return self.r * self.a

    @property
    def dx(self):
        return self.p * self.a - self.D

    @property
    def dy(self):
        return self.L - self.s * self.b

    @property
    def W(self):
        return self.h * self.D + self.dx

    @property
    def H(self):
        return self.h * self.L - self.dy

    @property
    def counts(self):
        return self.h * self.p * self.s, self.h * (self.h - 1) * self.q * self.r

    @property
    def instance(self):
        return self.W, self.H, self.a, self.b, sum(self.counts)

    def tile(self, index):
        """One ordinary tile of the identity layout, with no matrix construction."""
        if type(index) is not int or not 0 <= index < sum(self.counts):
            raise IndexError(index)
        A = self.p * self.s
        B = self.q * self.r
        row, offset = divmod(index, A + (self.h - 1) * B)
        if offset < row * B:
            col, local = divmod(offset, B)
        elif offset < row * B + A:
            dy, dx = divmod(offset - row * B, self.p)
            return (
                row * self.D + dx * self.a,
                row * self.L + dy * self.b,
                self.a,
                self.b,
            )
        else:
            col, local = divmod(offset - A, B)
            col += 1
        dy, dx = divmod(local, self.q)
        x = col * self.D + (self.dx if col > row else 0)
        y = row * self.L - (self.dy if col < row else 0)
        return x + dx * self.b, y + dy * self.a, self.b, self.a

    def word(self, swapped=False):
        """One order bit followed by h, q, p, r and s in fixed-width fields."""
        if type(swapped) is not bool:
            raise ValueError("a Boolean order flag is required")
        bits = max(self.W, self.H).bit_length()
        fields = self.h, self.q, self.p, self.r, self.s
        return str(int(swapped)) + "".join(format(v, f"0{bits}b") for v in fields)


def read_word(W, H, a, b, n, word):
    """Verify a bit string for the original five inputs, returning a reader or None."""
    if not all(_integer(t) for t in (W, H, a, b, n)) or type(word) is not str:
        return None
    bits = max(W, H).bit_length()
    if len(word) != 5 * bits + 1 or any(c not in "01" for c in word):
        return None
    if word[0] == "1":
        a, b = b, a
    h, q, p, r, s = (int(word[i : i + bits], 2) for i in range(1, len(word), bits))
    try:
        candidate = Family(h, a, b, q, p, r, s)
    except ValueError:
        return None
    if (candidate.W, candidate.H) != (W, H) or n > sum(candidate.counts):
        return None
    return candidate


def accepts(W, H, a, b, n, record):
    """Sufficient witness on original dimensions, complete for the stated family.

    A record is a tuple (h,q,p,r,s). The price directions label the tile
    of width a and height b as A. No explicit matrix or tile list is read.
    Rejection only rules out this particular witness.
    """
    if type(record) is not tuple or len(record) != 5:
        return False
    if not all(_integer(x) for x in (W, H, a, b, n, *record)):
        return False
    if max(record) > max(W, H):
        return False
    h, q, p, r, s = record
    try:
        family = Family(h, a, b, q, p, r, s)
    except ValueError:
        return False
    return W == family.W and H == family.H and n <= sum(family.counts)


@dataclass(frozen=True)
class Grid:
    x: int
    y: int
    w: int
    h: int
    columns: int
    rows: int
    weight: int

    @property
    def count(self):
        return self.columns * self.rows

    def tile(self, index):
        """Return one tile as x, y, width, height, weight numerator."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError(index)
        row, col = divmod(index, self.columns)
        return self.x + col * self.w, self.y + row * self.h, self.w, self.h, self.weight

    def event(self):
        """The whole array covers this rectangle with constant weight."""
        return (
            self.x,
            self.y,
            self.x + self.w * self.columns,
            self.y + self.h * self.rows,
            self.weight,
        )


def _square(A, h, d):
    _require(type(A) in (tuple, list) and len(A) == h, "order mismatch")
    for row in A:
        _require(type(row) in (tuple, list) and len(row) == h, "row size mismatch")
        _require(all(type(z) is int and 0 <= z <= d for z in row), "bad numerator")
        _require(sum(row) == d, "wrong row sum")
    _require(all(sum(col) == d for col in zip(*A)), "wrong column sum")


def _prefix(A):
    table = [[0] * (len(A) + 1)]
    for row in A:
        out = [0]
        running = 0
        for i, z in enumerate(row):
            running += z
            out.append(running + table[-1][i + 1])
        table.append(out)
    return table


@dataclass(frozen=True)
class Pair:
    Z: tuple
    V: tuple
    denominator: int

    def __post_init__(self):
        _require(_integer(self.denominator), "positive denominator required")
        _require(type(self.Z) in (tuple, list) and len(self.Z) >= 2, "missing matrix")
        _square(self.Z, self.h, self.denominator)
        _square(self.V, self.h - 1, self.denominator)
        object.__setattr__(self, "Z", tuple(map(tuple, self.Z)))
        object.__setattr__(self, "V", tuple(map(tuple, self.V)))
        S, T = _prefix(self.Z), _prefix(self.V)
        d = self.denominator
        for j, i in product(range(self.h), repeat=2):
            _require(
                max(S[j][i], S[j + 1][i + 1] - d)
                <= T[j][i]
                <= min(S[j + 1][i], S[j][i + 1]),
                "failed interlacing",
            )

    @property
    def h(self):
        return len(self.Z)

    def arrays(self, model):
        _require(self.h == model.h, "order mismatch")
        S, T = _prefix(self.Z), _prefix(self.V)
        f = model
        for j, i in product(range(self.h), repeat=2):
            z = self.Z[j][i]
            P = S[j + 1][i] - S[j][i]
            Q = S[j][i + 1] - S[j][i]
            c = T[j][i] - S[j][i]
            if z:
                yield Grid(i * f.D, j * f.L, f.a, f.b, f.p, f.s, z)
            shifts = (
                (0, 0, self.denominator - z - P - Q + c),
                (1, 0, P - c),
                (0, 1, Q - c),
                (1, 1, c),
            )
            for u, v, weight in shifts:
                if weight:
                    yield Grid(
                        i * f.D + u * f.dx,
                        j * f.L - v * f.dy,
                        f.b,
                        f.a,
                        f.q,
                        f.r,
                        weight,
                    )

    def vacancies(self, model):
        _require(self.h == model.h, "order mismatch")
        for j, i in product(range(1, self.h), repeat=2):
            weight = self.V[j - 1][i - 1]
            if weight:
                x, y = i * model.D, j * model.L
                yield x, y - model.dy, x + model.dx, y, weight

    def check(self, model):
        """Verify orientation totals, support and all prescribed cell loads.

        Add vacancy rectangles to the arrays. The sum must be a constant
        equal to the denominator. Accumulate only the finitely many corner
        updates; their prefix sums give the coverage on all open cells.
        """
        counts = [0, 0]
        delta = {}

        def add(x, y, X, Y, value):
            _require(
                0 <= x < X <= model.W and 0 <= y < Y <= model.H, "outside the pallet"
            )
            _require(_integer(value), "nonpositive weight")
            for key, sign in (((x, y), 1), ((X, y), -1), ((x, Y), -1), ((X, Y), 1)):
                delta[key] = delta.get(key, 0) + sign * value

        for grid in self.arrays(model):
            orientation = int((grid.w, grid.h) != (model.a, model.b))
            _require(
                not orientation or (grid.w, grid.h) == (model.b, model.a), "bad type"
            )
            counts[orientation] += grid.weight * grid.count
            add(*grid.event())
        for event in self.vacancies(model):
            add(*event)
        d = self.denominator
        _require(tuple(counts) == tuple(d * n for n in model.counts), "incorrect count")
        expected = {
            (0, 0): d,
            (model.W, 0): -d,
            (0, model.H): -d,
            (model.W, model.H): d,
        }
        _require({k: v for k, v in delta.items() if v} == expected, "coverage mismatch")
        return True


def identity(h):
    _require(_integer(h) and h >= 2, "order must be at least two")

    def matrix(n):
        return [[int(i == j) for i in range(n)] for j in range(n)]

    return Pair(matrix(h), matrix(h - 1), 1)


def half():
    return Pair(
        ((1, 1, 0, 0), (0, 1, 0, 1), (1, 0, 1, 0), (0, 0, 1, 1)),
        ((1, 1, 0), (1, 0, 1), (0, 1, 1)),
        2,
    )


def denominator(m):
    """An order m+3 vertex containing weight 1/m."""
    _require(_integer(m) and m >= 2, "denominator must be at least two")
    h = m + 3
    Z = [[0] * h for _ in range(h)]
    V = [[0] * (h - 1) for _ in range(h - 1)]
    for j in range(2, m + 2):
        Z[0][j] = Z[j][0] = V[0][j] = V[j][0] = 1
        Z[j][j] = m - 1
        if j <= m:
            V[j][j] = m - 1
    Z[1][-1] = Z[-1][1] = m
    V[1][-1] = V[-1][1] = m - 1
    V[1][1] = 1
    return Pair(Z, V, m)


def chain(n):
    """An order 5n vertex containing weight 2^(-n).

    This constructs the two matrices explicitly in space polynomial in
    the order. It makes no claim of polynomial dependence on log(n).
    """
    _require(_integer(n), "positive block count required")
    h = 5 * n
    den = 1 << n
    Z = [[0] * h for _ in range(h)]
    for t in range(1, n + 1):
        b = 5 * (t - 1)
        x = den >> t
        d = x if t < n else den
        Z[b][b + 2] = Z[b + 2][b] = x
        Z[b][b + 3] = Z[b + 3][b] = x
        Z[b + 2][b + 2] = den - x
        Z[b + 3][b + 3] = d - x
        Z[b + 1][b + 4] = Z[b + 4][b + 1] = d
        Z[b + 3][b + 4] = Z[b + 4][b + 3] = den - d
        if t < n:
            Z[b + 1][b + 5] = Z[b + 5][b + 1] = den - x
    S = _prefix(Z)
    T = [[min(S[j + 1][i], S[j][i + 1]) for i in range(h)] for j in range(h)]
    V = [
        [T[j + 1][i + 1] - T[j][i + 1] - T[j + 1][i] + T[j][i] for i in range(h - 1)]
        for j in range(h - 1)
    ]
    return Pair(Z, V, den)


def _rank(rows):
    """Rank of sparse integer rows by fraction-free elimination."""
    basis = {}
    for current in rows:
        while current:
            col = min(current)
            if col not in basis:
                basis[col] = current
                break
            pivot = basis[col]
            u, v = current[col], pivot[col]
            g = gcd(u, v)
            u //= g
            v //= g
            current = {
                j: t
                for j in current.keys() | pivot.keys()
                if (t := v * current.get(j, 0) - u * pivot.get(j, 0))
            }
            g = gcd(*current.values())
            if g > 1:
                current = {k: x // g for k, x in current.items()}
    return len(basis)


def vertex(pair):
    """Check extremality by exact rank in the nonzero matrix coordinates."""
    support = [
        (which, i, j)
        for which, A in enumerate((pair.Z, pair.V))
        for j, row in enumerate(A)
        for i, z in enumerate(row)
        if z
    ]
    S, T = _prefix(pair.Z), _prefix(pair.V)
    h = pair.h

    def equations():
        for which in (0, 1):
            for line in range(h - which):
                for axis in (1, 2):
                    yield {
                        k: 1
                        for k, t in enumerate(support)
                        if t[0] == which and t[axis] == line
                    }
        for i, j in product(range(h), repeat=2):
            for dx, dy in product((0, 1), repeat=2):
                if T[j][i] + dx * dy * pair.denominator != S[j + dy][i + dx]:
                    continue
                yield {
                    k: 1 if ind else -1
                    for k, (ind, x, y) in enumerate(support)
                    if ((x < i and y < j) if ind else (x < i + dx and y < j + dy))
                }

    return _rank(equations()) == len(support)
