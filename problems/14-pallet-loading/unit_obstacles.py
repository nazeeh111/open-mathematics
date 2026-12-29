"""Products of unit grids in rational orthogonal regions.

The region is described by sorted rational coordinates on each axis and
the pairs of zero-based indices of its allowed arrangement cells. The
footprint of Grid(x,y,r,c) is [x,x+r] times [y,y+c]. Integers and
fractions.Fraction are accepted for coordinates. No tile expansion.
"""

from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from fractions import Fraction
from itertools import pairwise


def _coordinate(t):
    return type(t) in (int, Fraction)


def _floor(t):
    return t // 1


@dataclass(frozen=True)
class Region:
    xs: tuple
    ys: tuple
    cells: frozenset

    def __post_init__(self):
        for axis in (self.xs, self.ys):
            if (
                type(axis) is not tuple
                or len(axis) < 2
                or not all(_coordinate(z) for z in axis)
                or not all(l < r for l, r in pairwise(axis))
            ):
                raise ValueError("Need strictly increasing rational axes")
        if type(self.cells) is not frozenset:
            raise ValueError("Cells must be a frozenset")
        for c in self.cells:
            if (
                type(c) is not tuple
                or len(c) != 2
                or not all(type(d) is int for d in c)
                or not 0 <= c[0] < len(self.xs) - 1
                or not 0 <= c[1] < len(self.ys) - 1
            ):
                raise ValueError("Invalid arrangement cell")

    @property
    def lines(self):
        return len(self.xs) + len(self.ys)


@dataclass(frozen=True)
class Grid:
    x: int | Fraction
    y: int | Fraction
    columns: int
    rows: int

    @property
    def count(self):
        return self.columns * self.rows

    def transpose(self):
        return Grid(self.y, self.x, self.rows, self.columns)


def verify(region, target, grids):
    """Verify a list of grids against an at-least target."""
    if (
        not isinstance(region, Region)
        or type(target) is not int
        or target < 0
        or type(grids) not in (tuple, list)
    ):
        return False
    total = 0
    for k, g in enumerate(grids):
        if (
            type(g) is not Grid
            or not _coordinate(g.x)
            or not _coordinate(g.y)
            or type(g.columns) is not int
            or type(g.rows) is not int
            or min(g.columns, g.rows) < 1
        ):
            return False
        if (
            g.x < region.xs[0]
            or g.x + g.columns > region.xs[-1]
            or g.y < region.ys[0]
            or g.y + g.rows > region.ys[-1]
        ):
            return False
        start = bisect_right(region.xs, g.x) - 1
        end = bisect_left(region.xs, g.x + g.columns)
        bottom = bisect_right(region.ys, g.y) - 1
        top = bisect_left(region.ys, g.y + g.rows)
        if any(
            (i, j) not in region.cells
            for i in range(start, end)
            for j in range(bottom, top)
        ):
            return False
        for h in grids[:k]:
            if (
                g.x < h.x + h.columns
                and h.x < g.x + g.columns
                and g.y < h.y + h.rows
                and h.y < g.y + g.rows
            ):
                return False
        total += g.count
    return total >= target


@dataclass(frozen=True)
class Estimate:
    references: int
    lower: int
    upper: int
    grids: tuple


def estimate(region):
    """Sample each horizontal and vertical component separately.

    The sample is epsilon to the left of the right edge, and epsilon below
    the top edge. A sufficiently small common epsilon need not be evaluated.
    """
    A, B, cells = region.xs, region.ys, region.cells
    bases = {}
    for i, j in sorted(cells):
        L = bases[i - 1, j][0] if (i - 1, j) in cells else A[i]
        D = bases[i, j - 1][1] if (i, j - 1) in cells else B[j]
        bases[i, j] = (L, D)
    grids = []
    count = 0
    for (i, j), (L, D) in bases.items():
        x = L + _floor(A[i] - L)
        y = D + _floor(B[j] - D)
        r = _floor(A[i + 1] - x)
        c = _floor(B[j + 1] - y)
        if not r or not c:
            continue
        count += r * c
        if r > 2:
            grids.append(Grid(x + 1, y, r - 2, c))
        if c > 2:
            grids.append(Grid(x, y + 1, 1, c - 2))
            if r > 1:
                grids.append(Grid(x + r - 1, y + 1, 1, c - 2))
    lower = sum(g.count for g in grids)
    area = sum((A[i + 1] - A[i]) * (B[j + 1] - B[j]) for i, j in cells)
    upper = min(_floor(area), count + 4 * len(A) * len(B))
    assert lower <= upper and count - lower <= 4 * len(cells)
    return Estimate(count, lower, upper, tuple(grids))


def _shift(walls, grids):
    """Collect integer slack between consecutive fixed coordinates in one gap."""
    coords = set(walls)
    weights = {x: 0 for x in walls}
    for g in grids:
        l, h = g.x, g.x + g.columns
        coords.update((l, h))
        weights[l] = weights.get(l, 0) - g.rows
        weights[h] = weights.get(h, 0) + g.rows
    order = sorted(coords)
    cut = [bisect_left(order, x) for x in walls]
    mapping = {}
    for i, j in pairwise(cut):
        block = order[i : j + 1]
        fs = [p % 1 for p in block]
        minimum = [int(y <= x) for x, y in pairwise(fs)]
        slack = _floor(block[-1]) - _floor(block[0]) - sum(minimum)
        assert slack >= 0
        suffix = 0
        best = 0
        where = len(minimum) - 1
        for k in reversed(range(1, len(block) - 1)):
            suffix += weights[block[k]]
            if suffix > best:
                where = k - 1
                best = suffix
        integer = _floor(block[0])
        mapping[block[0]] = block[0]
        for k, d in enumerate(minimum):
            integer += d + (slack if k == where else 0)
            mapping[block[k + 1]] = integer + fs[k + 1]
        assert mapping[block[-1]] == block[-1]
    return tuple(
        Grid(mapping[g.x], g.y, _floor(mapping[g.x + g.columns] - mapping[g.x]), g.rows)
        for g in grids
    )


def snap(region, grids):
    """Improve a valid grid list with origins aligned to wall residues."""
    if not verify(region, 0, grids):
        raise ValueError("Not a packing")
    X = {x % 1 for x in region.xs}
    Y = {y % 1 for y in region.ys}
    if any(g.x % 1 not in X or g.y % 1 not in Y for g in grids):
        raise ValueError("Grid offset missing from wall residues")
    first = _shift(region.xs, grids)
    second = _shift(region.ys, tuple(g.transpose() for g in first))
    result = tuple(g.transpose() for g in second)
    if not verify(region, sum(g.count for g in grids), result):
        raise ArithmeticError("Endpoint shift failed")
    return result


def encode(region, grids):
    """Encode an improved packing by four small triples per grid."""
    grids = snap(region, grids)

    def endpoint(walls, t):
        i = min(range(len(walls)), key=lambda z: abs(_floor(t) - _floor(walls[z])))
        j = next(z for z, u in enumerate(walls) if u % 1 == t % 1)
        delta = _floor(t) - _floor(walls[i])
        assert abs(delta) <= 2 * len(grids) + 1
        return i, j, delta

    return tuple(
        (
            endpoint(region.xs, g.x),
            endpoint(region.xs, g.x + g.columns),
            endpoint(region.ys, g.y),
            endpoint(region.ys, g.y + g.rows),
        )
        for g in grids
    )


def decode(region, code):
    """Recover coordinates. Verify the result separately before using it."""
    if type(code) not in (tuple, list):
        raise ValueError("Invalid code")

    def endpoint(walls, c):
        if (
            type(c) not in (tuple, list)
            or len(c) != 3
            or not all(type(x) is int for x in c)
        ):
            raise ValueError("Bad endpoint")
        i, j, d = c
        if (
            not 0 <= i < len(walls)
            or not 0 <= j < len(walls)
            or abs(d) > 2 * len(code) + 1
        ):
            raise ValueError("Endpoint out of range")
        return _floor(walls[i]) + d + walls[j] % 1

    out = []
    for row in code:
        if type(row) not in (tuple, list) or len(row) != 4:
            raise ValueError("Bad grid")
        l, r = endpoint(region.xs, row[0]), endpoint(region.xs, row[1])
        d, u = endpoint(region.ys, row[2]), endpoint(region.ys, row[3])
        if l >= r or d >= u or (r - l) % 1 or (u - d) % 1:
            raise ValueError("Bad dimensions")
        out.append(Grid(l, d, _floor(r - l), _floor(u - d)))
    return tuple(out)


def as_unit_grids(grids, width, height):
    """Scale a homogeneous physical grid list, keeping each row/column count.

    The two scale factors and all lower coordinates must be exact.
    """
    if (
        not _coordinate(width)
        or not _coordinate(height)
        or min(width, height) <= 0
        or type(grids) not in (tuple, list)
    ):
        raise ValueError("Invalid scale or grid list")
    out = []
    for g in grids:
        if (
            type(g) is not Grid
            or not _coordinate(g.x)
            or not _coordinate(g.y)
            or not all(type(t) is int and t > 0 for t in (g.columns, g.rows))
        ):
            raise ValueError("Invalid grid fields")
        out.append(Grid(Fraction(g.x, width), Fraction(g.y, height), g.columns, g.rows))
    return tuple(out)


def frozen_region(W, H, a, b, horizontal):
    """Remove physical width-b height-a grids. Scale free a by b tiles to unit squares."""
    if not all(_coordinate(t) and t > 0 for t in (W, H, a, b)):
        raise ValueError("Invalid dimensions")
    fixed_box = Region((0, Fraction(W, b)), (0, Fraction(H, a)), frozenset({(0, 0)}))
    if not verify(fixed_box, 0, as_unit_grids(horizontal, b, a)):
        raise ValueError("The prescribed grids are not a packing")
    xs, ys = {0, Fraction(W, a)}, {0, Fraction(H, b)}
    rectangles = []
    for g in horizontal:
        l, r = Fraction(g.x, a), Fraction(g.x + g.columns * b, a)
        d, u = Fraction(g.y, b), Fraction(g.y + g.rows * a, b)
        xs.update([l, r])
        ys.update([d, u])
        rectangles.append((l, r, d, u))
    X, Y = tuple(sorted(xs)), tuple(sorted(ys))
    keep = frozenset(
        (i, j)
        for i, x in enumerate(X[:-1])
        for j, y in enumerate(Y[:-1])
        if not any(l <= x < r and d <= y < u for l, r, d, u in rectangles)
    )
    return Region(X, Y, keep)


def aligned(region):
    """Exact unit packing when all x cuts except possibly the right wall are integral."""
    X, Y = region.xs, region.ys
    if any(x % 1 for x in X[:-1]):
        raise ValueError("An internal abscissa is not integral")
    out = []
    for i, (x, x1) in enumerate(pairwise(X)):
        width = _floor(x1 - x)
        if width == 0:
            continue
        start = None
        for j in range(len(Y)):
            if (i, j) in region.cells:
                if start is None:
                    start = Y[j]
            elif start is not None:
                height = _floor(Y[j] - start)
                if height:
                    out.append(Grid(x, start, width, height))
                start = None
    return tuple(out)
