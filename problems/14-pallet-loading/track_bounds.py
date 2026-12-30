"""Binary tests and layout access for the track bound in pallet loading.

Coordinates returned by Plan.tile use the input axis order and original units.
The decision and verifier use integer arithmetic only.  A missing answer is
inconclusive.  Some rationally dilated blocks require explicit expansion.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import ceil, gcd
from typing import NamedTuple


class Rectangle(NamedTuple):
    x: int
    y: int
    w: int
    h: int


def check_positive(*values):
    if any(type(x) is not int or x < 1 for x in values):
        raise ValueError("expected positive integers")


def check_family(k, s, h):
    check_positive(k, s, h)
    if k < 3 or h >= s:
        raise ValueError("need K >= 3 and 0 < h < s")


def sharp(k, s, h):
    """Whether the full track ratio is attainable."""
    check_family(k, s, h)
    return s * s + h * h - k * s * h <= gcd(s, h) ** 2


def admissible(k, s, h):
    """Largest ratio <= s/h at which the track bound is sharp."""
    if sharp(k, s, h):
        z = gcd(s, h)
        return s // z, h // z
    b, c = k, 1
    while b * h > s * c:
        b, c = k * b - c, b
    return b, c


def rates(k, s, h):
    """Necessary peak per unit weight for the track, long and short tests."""
    check_family(k, s, h)
    chain = Fraction(s, k * s - h)
    if sharp(k, s, h):
        return chain, chain, chain
    Q, R = admissible(k, s, h)
    A = Q - R
    return (
        chain,
        Fraction(Q * s - R, Q * (k * s - h - 1)),
        Fraction(A * s + Q, A * (k * s - h) + k * Q - R),
    )


def lower(k, s, h, t):
    """Necessary integer budget, including the obstruction at short equality."""
    check_positive(t)
    chain, long_bound, short_bound = rates(k, s, h)
    d = ceil(t * max(chain, long_bound, short_bound))
    if s > k * h and short_bound * t == d and not sharp(k + 1, s + 1 - h, s - k * h):
        d += 1
    return d


def rotation(k, s, h):
    """The numerator and denominator of the extra rate in the circular construction."""
    r = s - h
    L = s + 1
    g = gcd(r, L)
    n = L // g if g > 1 else -pow(r, -1, L) % L
    return (n * r + L - 1) // L, n


def rotation_tile(k, s, h, a, b, p, q, i, j):
    """Read a tile of lane i by its in-lane tile index j."""
    f = (k - 1) * (s + 1) - h
    m, n = rotation(k, s, h)
    z = ((i + 1) * n - 1) // ((k - 1) * n + m)
    rank = i - ((k - 1) * z + z * m // n)
    end = ((z % n) * (s - h)) % (s + 1)
    if rank == 0 and end > 0:
        runs = ((True, s - end, z), (False, f, z), (True, end, z - 1))
    else:
        head = (s + 1) * rank - end
        runs = ((False, head, z + 1), (True, s, z), (False, f - head, z))
    bottom = 0
    for typ, count, offset in runs:
        width, height, size = (a, b, p) if typ else (b, a, q)
        if j < count * size:
            row, col = divmod(j, size)
            return Rectangle(
                i * q * b + offset * (p * a - q * b) + col * width,
                bottom + row * height,
                width,
                height,
            )
        bottom += count * height
        j -= count * size
    raise ArithmeticError("invalid rotation index")


class Block(NamedTuple):
    repetitions: int
    d: int
    g: int


def blocks(k, s, h, t):
    """Decompose the sufficient budget into at most two replicated blocks."""
    check_positive(t)
    b, c = admissible(k, s, h)
    d = ceil(Fraction(b * t, k * b - c))
    m, r = divmod(d, b)
    if m:
        yield Block(m, b, c)
    if r:
        g = (r * c + b - 1) // b
        e = gcd(r, g)
        yield Block(e, r // e, g // e)


@lru_cache(maxsize=16)
def reader(k, s, h, d, g):
    from track_index import Extended

    return Extended(k, d, g, s, h)


def explicit_tile(k, s, h, d, g, a, b, p, q, i, j):
    """Fallback on a single rationally stretched block. This can be expensive."""
    from track_arrays import layered

    for index, lane in enumerate(layered(k, s, h, d, g)):
        if index != i:
            continue
        bottom = 0
        for typ, offset in lane:
            width, height, size = (a, b, p) if typ else (b, a, q)
            if j < size:
                return Rectangle(
                    i * q * b + offset * (p * a - q * b) + j * width,
                    bottom,
                    width,
                    height,
                )
            j -= size
            bottom += height
    raise ArithmeticError("invalid expanded index")


@dataclass(frozen=True)
class Plan:
    """Compact description of a packing. Length parameters are in original units."""

    k: int
    s: int
    h: int
    t: int
    a: int
    b: int
    p: int
    q: int
    transpose: bool = False

    def __post_init__(self):
        check_family(self.k, self.s, self.h)
        check_positive(self.t, self.a, self.b, self.p, self.q)
        if not (0 < self.s * (self.b - self.a) < self.a and self.delta > 0):
            raise ValueError("need 0 < s(b-a) < a and pa > qb")
        if type(self.transpose) is not bool:
            raise ValueError("transpose must be boolean")

    @property
    def f(self):
        return (self.k - 1) * (self.s + 1) - self.h

    @property
    def height(self):
        return self.f * self.a + self.s * self.b

    @property
    def count(self):
        return self.t * (self.f * self.q + self.s * self.p)

    @property
    def delta(self):
        return self.p * self.a - self.q * self.b

    @property
    def base(self):
        return self.t * self.q * self.b

    @property
    def necessary(self):
        """Necessary budget for a schedule."""
        return lower(self.k, self.s, self.h, self.t)

    @property
    def layered(self):
        return sum(rep * d for rep, d, g in blocks(self.k, self.s, self.h, self.t))

    @property
    def rotated(self):
        m, n = rotation(self.k, self.s, self.h)
        return ceil(Fraction(n * self.t, (self.k - 1) * n + m))

    @property
    def indexed_layers(self):
        return all(
            d == 1 or (self.s // d) * g >= self.h
            for rep, d, g in blocks(self.k, self.s, self.h, self.t)
        )

    @property
    def use_rotation(self):
        return self.rotated < self.layered or (
            self.rotated == self.layered and not self.indexed_layers
        )

    @property
    def direct(self):
        """True if every tile has direct bit-polynomial access."""
        return self.use_rotation or self.indexed_layers

    @property
    def upper(self):
        return self.base + self.delta * min(self.layered, self.rotated)

    @property
    def lower(self):
        """Necessary width only when the next row price suffices."""
        if not (
            gcd(self.p, self.q) == 1
            and self.p * (self.f - 1) < self.q * self.f
            and (self.f - 1) * (self.b - self.a) < self.a
            and self.p * self.necessary * self.delta
            <= self.b + pow(self.q, -1, self.p) * self.delta
        ):
            raise ValueError("the next-price hypotheses do not hold")
        return self.base + self.necessary * self.delta

    @property
    def minimum(self):
        try:
            bound = self.lower
        except ValueError:
            return None
        return self.upper if bound == self.upper else None

    def _layer_tile(self, i, j, expand):
        spent = 0
        prefix = 0
        k, s, h = self.k, self.s, self.h
        for rep, d, g in blocks(k, s, h, self.t):
            T = k * d - g
            if i >= rep * T:
                i -= rep * T
                prefix += rep * T
                spent += rep * d
                continue
            block, lane = divmod(i, T)
            shift = (prefix + block * T) * self.q * self.b + (
                spent + block * d
            ) * self.delta
            if d == 1:
                head = lane * (s + 1)
                for typ, n, off in (
                    (False, head, 1),
                    (True, s, 0),
                    (False, self.f - head, 0),
                ):
                    q = self.p if typ else self.q
                    if j < n * q:
                        row, col = divmod(j, q)
                        w, z = (self.a, self.b) if typ else (self.b, self.a)
                        y = 0 if off else head * self.a + (0 if typ else s * self.b)
                        return Rectangle(
                            shift + lane * self.q * self.b + off * self.delta + col * w,
                            y + row * z,
                            w,
                            z,
                        )
                    j -= n * q
                raise ArithmeticError("invalid single-width lane")
            if (s // d) * g >= h:
                Treader = reader(k, s, h, d, g)
                size = self.f * self.q + s * self.p
                x, y, w, z = Treader.tile(
                    self.a, self.b, self.p, self.q, lane * size + j
                )
            elif expand:
                x, y, w, z = explicit_tile(
                    k, s, h, d, g, self.a, self.b, self.p, self.q, lane, j
                )
            else:
                raise ValueError("a rationally dilated block requires expand=True")
            return Rectangle(shift + x, y, w, z)
        raise ArithmeticError("invalid lane address")

    def tile(self, index, *, expand=False):
        """Read one tile. Enable expand to allow explicit rational dilation."""
        if type(index) is not int or not 0 <= index < self.count:
            raise IndexError("tile index out of range")
        lane, j = divmod(index, self.f * self.q + self.s * self.p)
        if self.use_rotation:
            tile = rotation_tile(
                self.k, self.s, self.h, self.a, self.b, self.p, self.q, lane, j
            )
        else:
            tile = self._layer_tile(lane, j, expand)
        return Rectangle(tile.y, tile.x, tile.h, tile.w) if self.transpose else tile


def thresholds(W, H, a, b, n):
    """Recover all promised axes from five original inputs."""
    check_positive(W, H, a, b, n)
    a, b = sorted((a, b))
    if a == b:
        return ()
    out = []
    for transpose, height in ((False, H), (True, W)):
        m, v = divmod(height, a)
        s = v // (b - a)
        f = m - s
        if not (f > s >= 2 and (f - 1) * (b - a) < a):
            continue
        k = 1 + (f + s) // (s + 1)
        h = (k - 1) * (s + 1) - f
        if k < 3 or not 0 < h < s:
            continue
        x = n * a // (f * a + s * b)
        y, r = divmod(n - f * x, s)
        if r or not (0 < x < y and (f - 1) * y < f * x):
            continue
        t = gcd(x, y)
        p, q = y // t, x // t
        if p * a <= q * b:
            continue
        layout = Plan(k, s, h, t, a, b, p, q, transpose)
        try:
            _ = layout.lower
        except ValueError:
            continue
        out.append(layout)
    return tuple(out)


def verify(W, H, a, b, n, witness):
    """Check the positive certificate by the proven construction."""
    check_positive(W, H, a, b, n)
    if type(witness) is not Plan:
        return False
    try:
        # Call the class validator even if a supplied object shadows the method.
        Plan.__post_init__(witness)
    except (ValueError, AttributeError, TypeError):
        return False
    if witness.transpose:
        W, H = H, W
    return (
        (witness.a, witness.b) == tuple(sorted((a, b)))
        and witness.count >= n
        and witness.upper <= W
        and witness.height <= H
    )


class Decision(NamedTuple):
    fits: bool
    witness: Plan | None
    upper: int | None


def decide(W, H, a, b, n):
    """A None result is inconclusive."""
    for layout in thresholds(W, H, a, b, n):
        width = H if layout.transpose else W
        if width < layout.lower:
            return Decision(False, None, n - 1)
        if width >= layout.upper:
            return Decision(True, layout, None)
    return None


def main():
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("W", "H", "a", "b", "n"):
        parser.add_argument(name, type=int)
    parser.add_argument("--tile", type=int)
    parser.add_argument("--expand", action="store_true")
    arg = parser.parse_args()
    data = arg.W, arg.H, arg.a, arg.b, arg.n
    try:
        result = decide(*data)
    except ValueError as err:
        parser.error(str(err))
    if result is None:
        print("Inconclusive")
        for layout in thresholds(*data):
            print("bounds", layout.lower, layout.upper, "transpose", layout.transpose)
    elif not result.fits:
        print("No, at most", result.upper)
    else:
        plan = result.witness
        assert verify(*data, plan)
        print("Yes", plan)
        print("width bounds", plan.lower, plan.upper, "direct", plan.direct)
        if arg.tile is not None:
            try:
                print(plan.tile(arg.tile, expand=arg.expand))
            except (IndexError, ValueError) as err:
                parser.error(str(err))


if __name__ == "__main__":
    main()
