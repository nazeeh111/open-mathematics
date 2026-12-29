"""Indexed rectangular splits for the two-band family of First split.

Only cyclic.py is required. The board and box positions use its normalized
coordinates. Each box exposes one or two filled grids or four grids around
an isolated vacancy. Box, grid and tile indices start at zero. No lookup
iterates over a number of stages depending on the input.
"""

from dataclasses import dataclass

from cyclic import Grid, normalized


@dataclass(frozen=True)
class Box:
    x: int
    y: int
    w: int
    h: int
    grids: tuple[Grid, ...]

    @property
    def count(self):
        return sum(g.columns * g.rows for g in self.grids)


def _transpose(box):
    grids = tuple(Grid(g.y, g.x, g.h, g.w, g.rows, g.columns) for g in box.grids)
    return Box(box.y, box.x, box.h, box.w, grids)


def _grid(x, y, width, height, w, h):
    columns, rx = divmod(width, w)
    rows, ry = divmod(height, h)
    if min(columns, rows) < 1 or rx or ry:
        raise ArithmeticError("nonintegral or empty grid")
    return Box(x, y, width, height, (Grid(x, y, w, h, columns, rows),))


def _return(x, y, a, b, d):
    return Box(
        x,
        y,
        2 * b - 1,
        2 * b - 1,
        (
            Grid(x, y, a, b, d, 1),
            Grid(x + b, y + b - 1, a, b, d, 1),
            Grid(x, y + b, b, a, 1, d),
            Grid(x + b - 1, y, b, a, 1, d),
        ),
    )


def _index(i, bound):
    if type(i) is not int or not 0 <= i < bound:
        raise IndexError("index outside the split")


@dataclass(frozen=True)
class Plan:
    s: int
    d: int
    t: int = 0
    transpose: bool = False

    def __post_init__(self):
        if not (
            type(self.s) is type(self.d) is type(self.t) is int
            and type(self.transpose) is bool
            and self.s >= 1
            and self.d >= self.s + 1
            and self.t >= 0
        ):
            raise ValueError("require s >= 1, d >= s+1, t >= 0 and a Boolean flag")

    @property
    def a(self):
        return 2 * self.s + 1

    @property
    def b(self):
        return self.d * self.a + 1

    @property
    def Q(self):
        return (self.s + 2) * (self.a - 1) + (self.s - 1) * self.a

    @property
    def W(self):
        return (self.Q + self.t * self.a) * self.b + 1

    @property
    def H(self):
        return 2 * self.b + (self.d + self.s + 1) * self.a

    @property
    def count(self):
        return self.W * self.H // (self.a * self.b)

    @property
    def boxes(self):
        return 8 * self.s

    @property
    def grids(self):
        return 12 * self.s - 1

    def _advance(self, i):
        return (i * (self.a - 1) + self.a * max(0, i - 2)) * self.b

    def _piece(self, name, i):
        a, b, s, d = self.a, self.b, self.s, self.d
        X = self._advance(i)
        next_x = self._advance(i + 1)
        base = (s - i) * a
        Y = X + (2 * i - 1 + a * (i > 1)) * b
        M, Z = Y - b + 1, Y + b
        T = X + (a - 1) * b * (i > 1) + 1
        if name == "c":
            return _grid(0, s * a + 2 * b, X, (d + 1) * a, b, a)
        if name == "g":
            return _grid(next_x, 0, self.W - next_x, 2 * b, a, b)
        if name == "h":
            return _grid(next_x + 1, 2 * b, self.W - next_x - 1, (d + s + 1) * a, b, a)
        if name == "A":
            return _grid(0, base, Z, a, b, a)
        if name == "B":
            prev = 0 if i == 1 else M - (2 * a - 1) * b - 1
            return _grid(prev, base + a, M - prev, 2 * b if i == 1 else b, a, b)
        if name == "C":
            return _grid(T, base + a + b, M - T, d * a, b, a)
        if name == "D":
            bottom = self.H - b if i == 1 else base + a + b
            return _grid(X, bottom, (a - 1) * b + 1, b, a, b)
        if name == "E":
            return _return(M, base + a, a, b, d)
        if name == "F":
            bottom = self.H - b - a if i == 1 else base + a + 2 * b
            return _grid(X + 1, bottom, (a - 1) * b, a if i == 1 else (d + i) * a, b, a)
        if name == "G":
            bottom = self.H - b - i * a
            return Box(
                T,
                bottom,
                a * b,
                b + i * a,
                (Grid(T, bottom, a, b, b, 1), Grid(T, bottom + b, b, a, a, i)),
            )
        if name == "J":
            return _grid(Z, base + b, next_x - Z, (d + 1) * a, b, a)
        raise ArithmeticError("unknown box")

    def _names(self, i):
        # Lower-case letters name the three exterior grids.
        if self.s == 1:
            return "cABEDFgh"
        if i == 1:
            return "cABEDFJ"
        if i == self.s:
            return "ABCDEFGgh"
        return "ABCDEJFG"

    def _box(self, i, name):
        # Reversing F and G equalizes the tile counts of the interior lists.
        if 1 < i < self.s and name in "FG":
            i = self.s + 1 - i
        box = self._piece(name, i)
        return _transpose(box) if self.transpose else box

    def _stage(self, i):
        return tuple(self._box(i, name) for name in self._names(i))

    def _locate(self, index, first, step):
        if self.s == 1 or index < first:
            return 1, index
        offset = index - first
        j = min(self.s - 2, offset // step)
        return j + 2, offset - j * step

    def box_at(self, index):
        """An arbitrary rectangular child including all its grids."""
        _index(index, self.boxes)
        i, j = self._locate(index, 7, 8)
        return self._box(i, self._names(i)[j])

    def grid_at(self, index):
        """A grid in box order, expanding mixed and return boxes."""
        _index(index, self.grids)
        i, j = self._locate(index, 10, 12)
        for name in self._names(i):
            size = 4 if name == "E" else 2 if name == "G" else 1
            if j < size:
                return self._box(i, name).grids[j]
            j -= size
        raise ArithmeticError("inconsistent grid count")

    def tile_at(self, index):
        """A tile in grid order, read row by row in the output frame."""
        _index(index, self.count)
        first = self._stage(1)
        before = sum(box.count for box in first)
        if index < before:
            return _tile(first, index)
        step = sum(box.count for box in self._stage(2)) if self.s > 2 else 1
        i, j = self._locate(index, before, step)
        return _tile(self._stage(i), j)


def _tile(boxes, index):
    for box in boxes:
        for g in box.grids:
            size = g.columns * g.rows
            if index < size:
                j, i = divmod(index, g.columns)
                return Grid(g.x + i * g.w, g.y + j * g.h, g.w, g.h, 1, 1)
            index -= size
    raise ArithmeticError("inconsistent split count")


def bounds(A, B, u, v):
    """Optimum and plan, or (None, None) outside this two-band model."""
    W, H, a, b, _ = normalized(A, B, u, v, 1)
    a, b = min(a, b), max(a, b)
    if a < 3 or a % 2 == 0:
        return None, None
    s = (a - 1) // 2
    d, rem = divmod(b - 1, a)
    if rem or d < s + 1:
        return None, None
    base = Plan(s, d)
    t, rem = divmod(max(W, H) - base.W, a * b)
    if t < 0 or rem or min(W, H) != base.H:
        return None, None
    plan = Plan(s, d, t, W < H)
    return plan.count, plan


def verify(A, B, u, v, n, plan):
    """Arithmetic check of the specified construction, without expansion."""
    normalized(A, B, u, v, n)
    total, expected = bounds(A, B, u, v)
    return (
        type(plan) is Plan and expected is not None and plan == expected and n <= total
    )
