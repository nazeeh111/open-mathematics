"""Lift a grid certificate to a longer tile side and to larger walls.

A seed uses normalized coordinates and coprime tile lengths. The side called
b can even start below a. A failed attempt to extend a particular drawing
makes no assertion about the optimum. The finite-basis theorem is an
existence result, and this file does not assume that a basis is known.
"""
from dataclasses import dataclass
from math import gcd

from cyclic import Grid, normalized, verify_grids


def _fill(z, a, b):
    j = z * pow(b, -1, a) % a
    return (z - j*b)//a, j


def _best(start, stop, b, intervals):
    """Maximize the weighted hits of one residue among half-open intervals.

    Each (x, length, repeat) contributes repeat per position of the
    selected residue. Full periods are constant and can be dropped.
    """
    if start >= stop:
        raise ValueError("cannot increase an empty class")
    events = {start: 0}
    for x, length, repeat in intervals:
        l, u = x % b, (x+length) % b
        if l != u:
            events[l] = events.get(l, 0) + repeat
            events[u] = events.get(u, 0) - repeat
    score = 0
    best = None
    for i in sorted(events):
        score += events[i]
        if start <= i < stop and (best is None or score > best[0]):
            best = (score, i)
    return best[1]


def _coordinate(old, new, a, b, B, intervals):
    """The endpoint map before appending strips, or None if inapplicable."""
    q, r = divmod(old, b)
    Q, R = divmod(new, B)
    up = R-r
    down = (B-R)-(b-r)
    if (min(Q-q, up, down) < 0 or (Q-q) % a or up % a
            or down % a or (not r and up)):
        return None
    marks = []
    if up:
        marks.append((_best(0, r, b, intervals), up))
    if down:
        marks.append((_best(r, b, b, intervals), down))

    def image(x):
        laps, pos = divmod(x, b)
        return x + laps*(B-b) + sum(delta for i, delta in marks if i < pos)

    return image


@dataclass(frozen=True)
class Seed:
    W: int
    H: int
    a: int
    b: int
    grids: tuple[Grid, ...]

    def valid(self):
        """Check the hypotheses for extension by tiled strips.

        Both walls must be nonnegative sums of the tile sides. Templates
        for grid_kernel.check use the same record without this restriction.
        """
        dims = self.W, self.H, self.a, self.b
        if (not all(type(x) is int and x > 0 for x in dims)
                or type(self.grids) is not tuple or gcd(self.a, self.b) != 1
                or self.a == self.b):
            return False
        if min(_fill(z, self.a, self.b)[0] for z in dims[:2]) < 0:
            return False
        return verify_grids(*dims, 1, self.grids)


def _strip(output, x, y, length, span, a, b, turn):
    """Append a strip of length parallel to the extension and height span."""
    if length == 0:
        return
    i, j = _fill(span, a, b)
    if min(i, j, length) < 0 or length % (a*b):
        raise ArithmeticError("ineligible strip")
    for w, h, rows in ((b, a, i), (a, b, j)):
        if rows:
            if turn:
                output.append(Grid(y, x, h, w, rows, length//w))
            else:
                output.append(Grid(x, y, w, h, length//w, rows))
            y += rows*h


def extend(A, B, side1, side2, seed):
    """Produce normalized grids on this pallet. Axes correspond in order.

    The fixed side is seed.a. The side seed.b may be increased by any
    nonnegative multiple of seed.a. Empty results use None. Check the
    requested count against the original five integers with verify_grids.
    """
    W, H, p, q, _ = normalized(A, B, side1, side2, 1)
    if type(seed) is not Seed or not seed.valid():
        raise ValueError("invalid normalized seed")
    a, b = seed.a, seed.b
    if a not in (p, q):
        return None
    d = p+q-a
    if d < b or (d-b) % a:
        return None
    along_x = [(g.x, g.w*g.columns, g.rows) for g in seed.grids if g.w == a]
    along_y = [(g.y, g.h*g.rows, g.columns) for g in seed.grids if g.h == a]
    f = _coordinate(seed.W, W, a, b, d, along_x)
    g = _coordinate(seed.H, H, a, b, d, along_y)
    if f is None or g is None:
        return None

    out = []
    for tile in seed.grids:
        x, y = f(tile.x), g(tile.y)
        u, v = (a, d) if tile.w == a else (d, a)
        cols, r = divmod(f(tile.x + tile.columns*tile.w)-x, u)
        rows, s = divmod(g(tile.y + tile.rows*tile.h)-y, v)
        if r or s:
            raise ArithmeticError("misaligned image")
        out.append(Grid(x, y, u, v, cols, rows))

    w, h = f(seed.W), g(seed.H)
    _strip(out, w, 0, W-w, h, a, d, False)
    _strip(out, h, 0, H-h, W, a, d, True)
    if not verify_grids(A, B, side1, side2, 1, out):
        raise ArithmeticError("incorrectly lifted geometry")
    return tuple(out)


def from_list(A, B, side1, side2, library):
    """Return the largest applicable construction, or None.

    For a complete list from the theorem this is optimal on compacted
    boards with both orientations. A partial list gives only lower bounds.
    """
    answers = (extend(A, B, side1, side2, seed) for seed in library)
    return max((p for p in answers if p is not None),
               key=lambda p: sum(g.columns*g.rows for g in p), default=None)
