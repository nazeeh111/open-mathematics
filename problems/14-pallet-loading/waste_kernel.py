"""A logarithmic-bit kernel for binary pallet loading with allowed waste K.

All public dimensions are positive integers. A grid is
(x, y, tile_width, tile_height, columns, rows), using the lower left corner.
Only the arithmetic kernel is intended for large arbitrary inputs. The
optional complete search enumerates column configurations of the kernel.

>>> plan = reduce_pallet(20101, 20302, 100, 101, 40405)
>>> plan.core
Instance(W=56, H=67, a=5, b=6, n=125)
>>> plan.core.waste
2
>>> verify(5, 5, 2, 3, 4, [(0,0,3,2,1,1), (3,0,2,3,1,1), (2,3,3,2,1,1), (0,2,2,3,1,1)])
True
"""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from math import gcd
from typing import NamedTuple

# Uniform waste bounds and short certificates for pallet loading, Thm 1.1.
LARGE_WALL = 10**10


class Instance(NamedTuple):
    W: int
    H: int
    a: int
    b: int
    n: int

    @property
    def waste(self):
        return self.W * self.H - self.n * self.a * self.b


class Grid(NamedTuple):
    x: int
    y: int
    w: int
    h: int
    cols: int
    rows: int


YES = Instance(1, 1, 1, 1, 1)
NO = Instance(1, 1, 1, 1, 2)


def _positive(values):
    if any(type(i) is not int or i <= 0 for i in values):
        raise ValueError("the five inputs must be positive integers")


def normalize(A: int, B: int, a: int, b: int, n: int) -> Instance:
    _positive((A, B, a, b, n))
    g = gcd(a, b)
    return Instance(A // g, B // g, min(a, b) // g, max(a, b) // g, n)


def deficit(z: Instance, m: int) -> int:
    r = z.W % m
    s = z.H % m
    return min(r * s, (m - r) * (m - s))


def _filling(x: int, a: int, b: int):
    """One pair i,j with x=i*a+j*b, or None. Here gcd(a,b)=1."""
    i = (x * pow(a, -1, b)) % b
    return (i, (x - i * a) // b) if i * a <= x else None


def _forced(z: Instance, m: int) -> tuple[int, int]:
    """Signed widths for a modulus greater than 2K."""
    r, s = z.W % m, z.H % m
    if r * s == z.waste:
        return r, s
    if (m - r) * (m - s) == z.waste:
        return r - m, s - m
    raise ValueError("no forced rectangular vacancy table")


def farey_gap(u: int, v: int, order: int) -> tuple[int, int, int, int]:
    """Return the two fractions bounding reduced u/v at the given order."""
    if not (0 < u < v and gcd(u, v) == 1 and 1 <= order < v):
        raise ValueError("need a reduced proper fraction of larger denominator")
    l, q, h, r = 0, 1, 1, 1
    while q + r <= order:
        left, right = u * q - v * l, v * h - u * r
        if left > right:
            t = min((left - 1) // right, (order - q) // r)
            l, q = l + t * h, q + t * r
        else:
            t = min((right - 1) // left, (order - r) // q)
            h, r = h + t * l, r + t * q
    return l, q, h, r


def _floor_sum(n: int, m: int, d: int, e: int) -> int:
    """Sum floor((i*d+e)/m), 0 <= i < n, by Euclidean division."""
    total = 0
    while True:
        whole, d = divmod(d, m)
        total += whole * n * (n - 1) // 2
        whole, e = divmod(e, m)
        total += whole * n
        h = n * d + e
        if h < m:
            return total
        n, e = divmod(h, m)
        m, d = d, m


def _predecessor(x: int, modulus: int, step: int, end: int) -> int:
    """Largest value <= x among i*step mod modulus, i from 0 to signed end."""
    d = step % modulus if end >= 0 else (-step) % modulus
    n = abs(end) + 1
    ref = _floor_sum(n, modulus, d, 0)

    def through(t):
        return n + ref - _floor_sum(n, modulus, d, modulus - 1 - t)

    target = through(x)
    lo, hi = 0, x
    while lo < hi:
        mid = (lo + hi) // 2
        if through(mid) < target:
            lo = mid + 1
        else:
            hi = mid
    return lo


def _signed(x: int, modulus: int, end: int) -> int:
    t = x % modulus if end >= 0 else -((-x) % modulus)
    if abs(t) > abs(end):
        raise ValueError("endpoint outside retained residue interval")
    return t


def _carry(x: int, a: int, b: int, c: int, d: int, ri: int | None, rj: int) -> int:
    """Carry a retained endpoint from sides (a,b) to (c,d)."""
    if (a, b) == (c, d):
        return x
    j = _signed(x, b, rj)
    z = (x - j) // b
    if ri is None:
        return z * d + j
    i = _signed(x, a, ri)
    t = (z - (i - j) * pow(b, -1, a)) // a
    return (t * c + (i - j) * pow(d, -1, c)) * d + j


@dataclass(frozen=True)
class SideChange:
    old: Instance
    new: Instance
    # If no interval is given for a modulus, all its labels are retained.
    first: tuple[int, int] | None
    second: tuple[int, int] | None

    def endpoint(self, x: int, axis: int, reverse: bool = False) -> int:
        """Collapse a grid endpoint, then carry its retained labels across."""
        if axis not in (0, 1):
            raise ValueError("axis must be 0 for width or 1 for height")
        if self.second is None:
            return x
        src, dst = (self.new, self.old) if reverse else (self.old, self.new)
        a, b = src.a, src.b
        i, j = x * pow(a, -1, b) % b, x * pow(b, -1, a) % a
        t = (x - i * a - j * b) // (a * b)
        ri = None if self.first is None else self.first[axis]
        rj = self.second[axis]
        i = _predecessor(i, b, pow(a, -1, b), rj)
        if ri is not None:
            j = _predecessor(j, a, pow(b, -1, a), ri)
        z = i * a + j * b + t * a * b
        return _carry(z, a, b, dst.a, dst.b, ri, rj)

    def transport(self, grids: Sequence[Grid], reverse: bool = False) -> list[Grid]:
        """Convert a verified exact grid packing without listing its tiles."""
        src, dst = (self.new, self.old) if reverse else (self.old, self.new)
        if not check_grids(src, grids):
            raise ValueError("expected an exact packing in the source instance")
        out = []
        for x, y, w, h, cols, rows in grids:
            l = self.endpoint(x, 0, reverse)
            r = self.endpoint(x + w * cols, 0, reverse)
            d = self.endpoint(y, 1, reverse)
            u = self.endpoint(y + h * rows, 1, reverse)
            if r == l or u == d:
                continue
            W, H = (dst.a, dst.b) if w == src.a else (dst.b, dst.a)
            if (r - l) % W or (u - d) % H:
                raise ArithmeticError("grid divisibility failed")
            out.append(Grid(l, d, W, H, (r - l) // W, (u - d) // H))
        if not check_grids(dst, out):
            raise ArithmeticError("transported grids failed verification")
        return out


def change_sides(z: Instance) -> SideChange:
    """Reduce both sides to at most 6K. Input must be normalized, K>0."""
    _positive(z)
    W, H, a, b, _ = z
    k = z.waste
    if a > b or gcd(a, b) != 1 or k <= 0 or max(deficit(z, a), deficit(z, b)) > k:
        raise ValueError("expected normalized data with positive admissible waste")
    if b <= 2 * k:
        return SideChange(z, z, None, None)
    second = _forced(z, b)
    if a <= 2 * k:
        first = None
        c = a
        d = 2 * k + 1 + (b - 2 * k - 1) % a
    else:
        first = _forced(z, a)
        _, q, _, r = farey_gap(pow(b, -1, a), a, 2 * k)
        c, d = q + r, 2 * q + r
    walls = [
        _carry(x, a, b, c, d, None if first is None else first[i], second[i])
        for i, x in enumerate((W, H))
    ]
    count, rem = divmod(walls[0] * walls[1] - k, c * d)
    if rem or count <= 0 or min(walls) <= 0:
        raise ArithmeticError("carrier failed area or positivity")
    return SideChange(z, Instance(*walls, c, d, count), first, second)


def width_threshold(H: int, a: int, b: int, k: int) -> int:
    """Sufficient threshold for deleting a period at fixed allowed waste."""
    if min(H, a, b, k) <= 0 or a >= b or gcd(a, b) != 1:
        raise ValueError("expected positive H,K and coprime a<b")
    p = a * b
    m, q = H // a, H // p
    steps = (4 * q + 1) * m + 4 * q
    return k + (k + 1) * p * (steps + 1) + 1


@dataclass(frozen=True)
class Reduction:
    original: Instance
    core: Instance
    reason: str
    answer: bool | None
    sides: SideChange | None = None
    periods: int = 0
    swap: bool = False

    def lift(self, grids: Sequence[Grid]) -> list[Grid]:
        """For a geometric core, lift a grid witness to the original units."""
        if self.sides is None:
            raise ValueError("arithmetic branch has no geometric core")
        if not check_grids(self.core, grids):
            raise ValueError("invalid core packing")
        out = [Grid(*g) for g in grids]
        if self.periods:
            full = self.sides.new
            W, H = (full.H, full.W) if self.swap else (full.W, full.H)
            i, j = _filling(H, full.a, full.b)
            p = full.a * full.b
            x = W - self.periods * p
            for y, w, h, rows in (
                (0, full.b, full.a, i),
                (i * full.a, full.a, full.b, j),
            ):
                if rows:
                    q = Grid(x, y, w, h, self.periods * p // w, rows)
                    if self.swap:
                        q = Grid(q.y, q.x, q.h, q.w, q.rows, q.cols)
                    out.append(q)
        out = self.sides.transport(out, reverse=True)
        g = gcd(self.original.a, self.original.b)
        result = [
            Grid(g * x, g * y, g * w, g * h, cols, rows)
            for x, y, w, h, cols, rows in out
        ]
        if not check_grids(self.original, result):
            raise ArithmeticError("failed original-coordinate verification")
        return result


def reduce_pallet(A: int, B: int, a: int, b: int, n: int) -> Reduction:
    """Produce a decision-equivalent five-integer instance in polynomial bit time.

    Arithmetic branches use fixed YES/NO instances and expose the answer.
    All other branches keep the exact normalized waste. They leave the packing
    decision to the core and permit geometric witness lifting.
    """
    original = Instance(A, B, a, b, n)
    z = normalize(*original)

    def solved(answer, reason):
        return Reduction(original, YES if answer else NO, reason, answer)

    if z.waste < 0:
        return solved(False, "area")
    if max(deficit(z, z.a), deficit(z, z.b)) > z.waste:
        return solved(False, "residues")
    if not z.waste:
        valid = (
            _filling(z.W, z.a, z.b) is not None and _filling(z.H, z.a, z.b) is not None
        )
        return solved(valid, "tiling")
    if min(z.W, z.H) < z.b:
        capacity = max((z.W // z.a) * (z.H // z.b), (z.W // z.b) * (z.H // z.a))
        return solved(z.n <= capacity, "one orientation")
    if z.a == 1:
        return solved(True, "bars")
    sm = change_sides(z)
    Z = sm.new
    W, H = max(Z.W, Z.H), min(Z.W, Z.H)
    a, b, k = Z.a, Z.b, Z.waste
    p = a * b
    if H >= LARGE_WALL * p and W * H >= 5 * a * (LARGE_WALL * p) ** 2:
        return solved(True, "uniform range")
    if H < LARGE_WALL * p and W > k and _filling(H, a, b) is None:
        return solved(False, "no full column")
    threshold = width_threshold(H, a, b, k)
    periods = 0
    if H < LARGE_WALL * p and W >= threshold:
        periods = 1 + (W - threshold) // p
    short = W - periods * p
    swapped = Z.W < Z.H
    walls = (H, short) if swapped else (short, H)
    core = Instance(*walls, a, b, Z.n - periods * H)
    if min(core) <= 0 or core.waste != k:
        raise ArithmeticError("width reduction failed area or positivity")
    return Reduction(original, core, "core", None, sm, periods, swapped)


def check_grids(z: Instance, grids: Sequence[Grid]) -> bool:
    """Check exact total count and every bounding rectangle in binary."""
    if not isinstance(grids, (list, tuple)):
        return False
    total, boxes = 0, []
    for grid in grids:
        if not isinstance(grid, (list, tuple)) or len(grid) != 6:
            return False
        if any(type(v) is not int for v in grid):
            return False
        x, y, w, h, cols, rows = grid
        if min(x, y) < 0 or min(cols, rows) <= 0:
            return False
        if (w, h) not in ((z.a, z.b), (z.b, z.a)):
            return False
        right, top = x + w * cols, y + h * rows
        if right > z.W or top > z.H:
            return False
        for l, d, r, u in boxes:
            if x < r and l < right and y < u and d < top:
                return False
        boxes.append((x, y, right, top))
        total += cols * rows
    return total == z.n


def verify(A: int, B: int, a: int, b: int, n: int, grids: Sequence[Grid]) -> bool:
    """Verify a kernel certificate. Use an empty list for an arithmetic YES."""
    plan = reduce_pallet(A, B, a, b, n)
    if plan.answer is not None:
        return plan.answer and isinstance(grids, (list, tuple)) and not grids
    return check_grids(plan.core, grids)


def _successors(z: Instance, x: int, active: tuple, used: int):
    """Fill a column from bottom to top, keeping exact vacancy expenditure.

    An active interval is (bottom, height, width still occupied). The width
    counts the column currently being filled.
    """
    W, H, a, b, _ = z
    cap = z.waste
    stack = [(0, 0, used, (), ())]
    while stack:
        y, i, used, nxt, starts = stack.pop()
        if y == H:
            yield (nxt, used), starts
            continue
        limit = active[i][0] if i < len(active) else H
        if limit == y:
            _, height, rem = active[i]
            if rem > 1:
                nxt += ((y, height, rem - 1),)
            stack.append((y + height, i + 1, used, nxt, starts))
            continue
        if used < cap:
            stack.append((y + 1, i, used + 1, nxt, starts))
        for w, h in ((a, b), (b, a)):
            if x + w <= W and y + h <= limit:
                more = nxt + ((y, h, w - 1),) if w > 1 else nxt
                tile = Grid(x, y, w, h, 1, 1)
                stack.append((y + h, i, used, more, starts + (tile,)))


def solve_core(z: Instance) -> tuple[Grid, ...] | None:
    """Complete reference search. Exponential in the numerical width of a cut."""
    _positive(z)
    if z.waste < 0:
        return None
    if z.H > z.W:
        r = solve_core(Instance(z.H, z.W, z.a, z.b, z.n))
        if r is None:
            return None
        return tuple(Grid(g.y, g.x, g.h, g.w, g.rows, g.cols) for g in r)
    layer = {((), 0): ()}
    for x in range(z.W):
        new = {}
        for (active, used), tiles in layer.items():
            for key, starts in _successors(z, x, active, used):
                if key not in new:
                    new[key] = tiles + starts
        if not new:
            return None
        layer = new
    result = layer.get(((), z.waste))
    if result is not None and not check_grids(z, result):
        raise ArithmeticError("invalid frontier reconstruction")
    return result


def certificate(A: int, B: int, a: int, b: int, n: int) -> tuple[Grid, ...] | None:
    """Return a verified kernel witness or None for NO. Search can be expensive."""
    plan = reduce_pallet(A, B, a, b, n)
    if plan.answer is not None:
        return () if plan.answer else None
    return solve_core(plan.core)


def _word(z: Instance, raw: bytes | None = None, grids: Sequence[Grid] | None = None):
    """Read or write at the leftmost point of least filled height.

    Keep a run-length representation of the filled height, even on malformed
    inputs. When writing, expand each tile of the supplied kernel packing.
    """
    target = z.n + z.waste
    if raw is not None:
        if type(raw) is not bytes or len(raw) != target:
            return None
    else:
        if not check_grids(z, grids):
            raise ValueError("a verified packing of the reduced instance is required")
        origins = {
            (x + i * w, y + j * h): (97 if w == z.a else 98)
            for x, y, w, h, cols, rows in grids
            for i in range(cols)
            for j in range(rows)
        }
        generated = bytearray()
    skyline = [(0, z.W, 0)]
    tiles = []
    for i in range(target):
        j = min(range(len(skyline)), key=lambda t: skyline[t][2])
        x, r, y = skyline[j]
        if raw is None:
            symbol = origins.get((x, y), 46)
            generated.append(symbol)
        else:
            symbol = raw[i]
        if symbol == 46:
            w, h = 1, 1
        elif symbol == 97:
            w, h = z.a, z.b
        elif symbol == 98:
            w, h = z.b, z.a
        else:
            return None
        if x + w > r or y + h > z.H:
            return None
        if symbol != 46:
            tiles.append(Grid(x, y, w, h, 1, 1))
        if x + w < r:
            skyline.insert(j + 1, (x + w, r, y))
        r = x + w
        y += h
        if j and skyline[j - 1][2] == y:
            x = skyline[j - 1][0]
            del skyline[j]
            j -= 1
        if j + 1 < len(skyline) and skyline[j + 1][2] == y:
            r = skyline[j + 1][1]
            del skyline[j + 1]
        skyline[j] = (x, r, y)
    if len(tiles) != z.n or skyline != [(0, z.W, z.H)]:
        return None
    return bytes(generated) if raw is None else tuple(tiles)


def encode(A: int, B: int, a: int, b: int, n: int, grids: Sequence[Grid]) -> bytes:
    """Encode a kernel certificate in n'+K symbols. Expands the core only."""
    plan = reduce_pallet(A, B, a, b, n)
    if plan.answer is not None:
        if not plan.answer or not verify(A, B, a, b, n, grids):
            raise ValueError("an arithmetic YES requires an empty grid list")
        return b""
    raw = _word(plan.core, grids=grids)
    if raw is None:
        raise ArithmeticError("could not encode a valid packing")
    return raw


def decode(A: int, B: int, a: int, b: int, n: int, raw: bytes):
    """Return verified core tiles, () for arithmetic YES, or None for rejection."""
    plan = reduce_pallet(A, B, a, b, n)
    if plan.answer is not None:
        return () if plan.answer and type(raw) is bytes and not raw else None
    return _word(plan.core, raw=raw) if type(raw) is bytes else None


def verify_word(A: int, B: int, a: int, b: int, n: int, raw: bytes) -> bool:
    """Check an explicit symbol certificate in polynomial combined bit time."""
    return decode(A, B, a, b, n, raw) is not None


def large_wall_bound(A: int, B: int, a: int, b: int, n: int) -> bool | None:
    """Test the two sufficient area bounds in the area section.

    Return True or False when area, residues, bars, tiling or a large-wall
    test decides, and None when no test applies. The second sufficient
    test uses the uniform-walls companion preprint. The geometric kernel
    and its witness checker do not require that companion.
    """
    z = normalize(A, B, a, b, n)
    W, H, a, b, _ = z
    p, k = a * b, z.waste
    if k < max(deficit(z, a), deficit(z, b)):
        return False
    if a == 1 or not k:
        return reduce_pallet(*z).answer
    if min(W, H) >= LARGE_WALL * p and W * H >= 25 * k * (LARGE_WALL * p) ** 2:
        return True
    c = 2 * 10**23
    if min(W, H) < c * p:
        return None
    inverse = pow(a, -1, b)
    j = min(inverse, b - inverse)
    scale = (c * p) ** 2
    if any(
        W * H * den >= scale * num for num, den in ((a, 1), (j, 1), (p, k), (k * j, b))
    ):
        return True
    return None
