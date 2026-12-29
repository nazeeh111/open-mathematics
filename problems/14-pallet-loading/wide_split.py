"""Indexed two-band hierarchy with one internal advance on wider boards.

Use the ordinary Plan of first_split at the first width and for short side
three. The returned plan's boxes are its first split. Each non-grid box
can next split into all of its constituent grids, which split by twos.
The two widths of interest use the same normalized coordinates.
"""

from dataclasses import dataclass

from cyclic import Grid, normalized

from first_split import Box, Plan, _grid, _index, _return, _tile, _transpose, bounds


def _internal(x, y, a, b, d):
    """The only internal advance. Its vacant column starts at x+(a-1)b."""
    u = (a - 1) * b
    cols = (u + 1) // a
    return Box(
        x,
        y,
        2 * u + 1,
        2 * b + a - 1,
        (
            Grid(x, y, a, b, cols, 1),
            Grid(x + u, y + b + a - 1, a, b, cols, 1),
            Grid(x, y + b, b, a, a - 1, d + 1),
            Grid(x + u + 1, y, b, a, a - 1, d + 1),
        ),
    )


@dataclass(frozen=True)
class WidePlan(Plan):
    def __post_init__(self):
        super().__post_init__()
        if self.s < 2 or self.t < 1:
            raise ValueError("the one-advance construction needs s >= 2 and t >= 1")

    @property
    def boxes(self):
        return 8 * self.s - 2

    @property
    def grids(self):
        return 12 * self.s + 1

    def _advance(self, i):
        return (i * (self.a - 1) + (i - 1) * self.a) * self.b

    def _piece(self, name, i):
        s, d, a, b = self.s, self.d, self.a, self.b
        X = self._advance(i)
        next_x = self._advance(i + 1)
        Z1 = (a + 1) * b
        height = (d + s + 1) * a
        if i == 1:
            L = X + a * b
            if name == "c":
                return _grid(0, 2 * b, X, height, b, a)
            if name == "B":
                return _grid(0, 0, X + 1, 2 * b, a, b)
            if name == "D":
                y = 2 * b + a - 1
                return Box(
                    X,
                    y,
                    a * b,
                    b + s * a,
                    (
                        Grid(X, y, a, b, b, 1),
                        Grid(X, y + b, b, a, a, s),
                    ),
                )
            if name == "F":
                return _grid(X + 1, 0, self.W - X - 1, a, b, a)
            if name == "E":
                return _return(X + 1, a, a, b, d)
            if name == "J":
                return _grid(Z1, s * a + b, L - Z1, (d + 1 - s) * a, b, a)
            if name == "I":
                return _internal(L, s * a + b, a, b, d)

        base = (s - i + 1) * a
        Y = X + (2 * i - 1 + a) * b
        M, Z = Y - b + 1, Y + b
        T = X + (a - 1) * b + 1
        if name == "A":
            return _grid(Z1, base, Z - Z1, a, b, a)
        if name == "B":
            prev = Z1 if i == 2 else M - (2 * a - 1) * b - 1
            return _grid(prev, base + a, M - prev, b, a, b)
        if name == "C":
            return _grid(T, base + a + b, M - T, b - 1, b, a)
        if name == "D":
            return _grid(X, base + a + b, T - X, b, a, b)
        if name == "E":
            return _return(M, base + a, a, b, d)
        if name == "F":
            return _grid(X + 1, base + a + 2 * b, T - X - 1, (d + i - 1) * a, b, a)
        if name == "G":
            y = base + 2 * b + a - 1
            return Box(
                T,
                y,
                a * b,
                b + (i - 1) * a,
                (
                    Grid(T, y, a, b, b, 1),
                    Grid(T, y + b, b, a, a, i - 1),
                ),
            )
        if name == "J":
            return _grid(Z, base + b, next_x - Z, b + a - 1, b, a)
        if name == "g":
            return _grid(next_x, a, self.W - next_x, 2 * b, a, b)
        if name == "h":
            return _grid(next_x + 1, 2 * b + a, self.W - next_x - 1, height - a, b, a)
        raise ArithmeticError("unknown box")

    def _names(self, i):
        if i == 1:
            return "cBDFEJI"
        if i == 2:
            return "ABCEGgh" if self.s == 2 else "ABCEGJ"
        if i == self.s:
            return "ABCDEFGgh"
        return "ABCDEJFG"

    def _box(self, i, name):
        if 2 < i < self.s and name in "FG":
            i = self.s + 2 - i
        box = self._piece(name, i)
        return _transpose(box) if self.transpose else box

    def _locate_wide(self, index, first, second, step):
        if index < first:
            return 1, index
        offset = index - first
        if self.s == 2 or offset < second:
            return 2, offset
        offset -= second
        j = min(self.s - 3, offset // step)
        return j + 3, offset - j * step

    def box_at(self, index):
        _index(index, self.boxes)
        i, j = self._locate_wide(index, 7, 6, 8)
        return self._box(i, self._names(i)[j])

    def grid_at(self, index):
        _index(index, self.grids)
        i, j = self._locate_wide(index, 14, 10, 12)
        for box in self._stage(i):
            if j < len(box.grids):
                return box.grids[j]
            j -= len(box.grids)
        raise ArithmeticError("inconsistent grid count")

    def tile_at(self, index):
        _index(index, self.count)
        first = self._stage(1)
        n = sum(box.count for box in first)
        if index < n:
            return _tile(first, index)
        second = self._stage(2)
        m = sum(box.count for box in second)
        if index < n + m:
            return _tile(second, index - n)
        step = sum(box.count for box in self._stage(3)) if self.s > 3 else 1
        i, j = self._locate_wide(index, n, m, step)
        return _tile(self._stage(i), j)


def hierarchy(A, B, u, v):
    """Return optimum count and an optimum hierarchy minimizing maximum arity."""
    count, p = bounds(A, B, u, v)
    if p is None or p.t == 0 or p.s == 1:
        return count, p
    return count, WidePlan(p.s, p.d, p.t, p.transpose)


def verify_hierarchy(A, B, u, v, n, plan):
    """Check the witness for an arbitrary positive count, deleting surplus tiles."""
    normalized(A, B, u, v, n)
    total, expected = hierarchy(A, B, u, v)
    return (
        expected is not None
        and type(plan) is type(expected)
        and plan == expected
        and n <= total
    )
