"""Access to track arrays with a single exceptional end row.

The reader works on binary integers. For m >= 1 and signed integer delta,
an array with parameters S,H has H labels of physical length s, S colors
of length h, and one color has h+delta in place of h. At the very top
we leave that end correction off, giving uniform colors and one label
of length s-delta in place of s. Neither the table nor any color is listed.
"""

from functools import lru_cache
from math import gcd

from track_index import Primitive, Table, ceildiv


def split(s, h, d, g):
    """Express (d,g) as multiples of at most two upper neighbors of h/s.

    Yields multiplicity, denominator and numerator. Both 1/1 and h/s are
    allowed. The neighbors are taken on the path to h/s from above.
    """
    if not (0 < h < s and 0 < g <= d and g * s >= d * h):
        raise ValueError("expected 0 < h/s <= g/d <= 1")
    a, b = 1, 0
    c, e = 1, 1
    while True:
        # b/a < h/s <= g/d <= e/c, with ae-bc=1.
        q = d * e - g * c
        p = a * g - b * d
        if not q:
            yield p, c, e
            return
        if q >= p:
            n = q // p
            c += n * a
            e += n * b
        else:
            w = a * h - b * s
            v = e * s - c * h
            n = (w - 1) // v
            if n:
                a += n * c
                b += n * e
            else:
                yield q, a + c, b + e
                yield p - q, c, e
                return


def coefficients(d, g, s, h):
    """Decompose (s,h)=m(d,g)+|delta|(c,e), cg-de=sign(delta)."""
    if not (1 <= g < d and gcd(d, g) == 1 and 1 <= h < s):
        raise ValueError("expected coprime d,g with 0 < g < d and 0 < h < s")
    delta = s * g - d * h
    sign = 1 if delta >= 0 else -1
    c = sign * pow(g, -1, d) % d
    e = (c * g - sign) // d
    m = sign * (h * c - s * e)
    if m < 1:
        raise ValueError("use neighbors of h/s for the requested sign")
    return m, delta, c, e


class _Cells:
    """Ranks and columns relative to a primitive array's levels."""

    def __init__(self, levels, s, h, delta, last):
        self.levels = levels
        self.S, self.H, self.M = levels.s, levels.h, levels.M
        self.k, self.op = levels.k, levels.op
        self.sign, self.beta = levels.sign, levels.beta
        self.s, self.h, self.m = s, h, self.k * h - s
        self.delta = delta
        self.adj = 0 if last else delta
        self.bot, self.top = levels.bot, levels.top
        self.cut, self.count = levels.cut, levels.count
        self.labels, self.labn = levels.labels, levels.labn
        self.F = lru_cache(maxsize=None)(self._F)
        self.J = lru_cache(maxsize=None)(self._J)
        self.lo = None
        if levels.lo is None:
            assert not last
            self.end = self.k - 1 if self.op else 0
            self.E = -self.M if self.op else 0
        else:
            self.lo = lo = _Cells(levels.lo, h, self.m, delta, False)
            self.E = self.sign * lo.Z
            u = self.k - 1 - lo.end if self.op else lo.end
            self.end = self.k - 1 - u
            self.len = self.m + delta
            self.start = u * h + (h - self.len if (u == 0) == self.op else 0)
            self.insert = (self.end + 1) * h - (self.len if u < self.end else 0)
            assert 0 < self.len < h
        self.Z = self.E + self.end

    def CF(self, z, x, k, j):
        """Colors at level z whose cell at x has ordered row/rank <= (k,j)."""
        return self.F(z, x, k, j)

    def G(self, E, j, p):
        """Top labels at E with rank j in flattened position <= p."""
        u, x = divmod(p, self.h)
        return self.J(E, j, u, x)

    def _n(self, E):
        # Base label of level E, or None.
        Z, e = (self.M, E + self.M) if self.op else (self.S, E)
        n = ceildiv(e * self.H, Z)
        return n if 0 <= n < self.H and n * Z // self.H == e else None

    def _base_J(self, E, j, u, x):
        if j >= self.s or not self.labn(E):
            return 0
        if self.H == 1:
            if self.op:
                if j >= self.s - (self.h + self.delta):
                    return int((self.k - 1, j - self.s + self.h + self.delta) <= (u, x))
                v, y = divmod(j, self.h)
                return int((v + self.M, y) <= (u, x))
            if j < self.h + self.delta:
                return int((0, j) <= (u, x))
            return int(divmod(j - self.delta, self.h) <= (u, x))
        n = self._n(E)
        if self.op:
            c = n * self.m + self.delta * (n > 0) - (E + self.M) * self.h
            length = self.m + self.delta * (n == 0)
            if not n and j >= self.s - (self.h + self.delta):
                return int((self.k - 1, j - self.s + self.h + self.delta) <= (u, x))
            return int(divmod(j + (length if j >= c else 0), self.h) <= (u, x))
        t = n * self.s + j
        v, y = (0, t) if t < self.h + self.delta else divmod(t - self.delta, self.h)
        return int((v - E, y) <= (u, x))

    def _earlier(self, z, u):
        if self.op:
            return self.labels(z) - self.labels(z - u)
        return self.labels(z - u - 1) - self.labels(z - self.k)

    def _base_F(self, z, x, k, j):
        if self.H == 1:
            if not self.count(z) or x >= self.h + self.delta * (z == self.Z):
                return 0
            u = z - self.E
            rank = z * self.h + x if self.op else z * self.h + x + self.delta * (z > 0)
            return int((u if self.op else self.k - 1 - u, rank) <= (k, j))
        if not self.op:
            if not 0 <= z < self.S or x >= self.h + self.delta * (z == 0):
                return 0
            n, b = divmod(z * self.h + self.delta * (z > 0) + x, self.s)
            return int((self.k - 1 - z + n * self.S // self.H, b) <= (k, j))
        # Plus complement of shifted windows.
        if x >= self.h:
            return int(
                z == self.Z
                and x < self.h + self.delta
                and (self.k - 1, self.s - self.h - self.delta + x) <= (k, j)
            )
        E = z - k
        val = self._earlier(z, k)
        t = z + self.M
        if 0 <= t < self.M:
            y = t * self.h + x
            b = 0 if y < self.m + self.delta else (y - self.delta) // self.m
            val -= int(t - b * self.M // self.H < k)
        n = self._n(E)
        if n is not None:
            c = n * self.m + self.delta * (n > 0) - (E + self.M) * self.h
            length = self.m + self.delta * (n == 0)
            b = k * self.h + x
            if (b < c or b >= c + length) and (
                n or k < self.k - 1 or x < self.h + self.delta
            ):
                val += int(b - length * (b >= c) <= j)
        return val

    def _special(self, j, u, x, adjust):
        """Membership for the distinguished label before or after correction."""
        if not 0 <= j < self.s - self.delta + adjust:
            return 0
        if self.insert <= j < self.insert + adjust:
            return int((self.end, self.h + j - self.insert) <= (u, x))
        if j >= self.insert + adjust:
            j -= adjust
        return int(divmod(j + self.len * (j >= self.start), self.h) <= (u, x))

    def _J(self, E, j, u, x):
        if j < 0:
            return self.labn(E)
        if self.lo is None:
            return self._base_J(E, j, u, x)
        p = min(self.k * self.h - 1, u * self.h + min(self.h - 1, max(-1, x)))
        n = self.labn(E)
        if p < j:
            val = 0
        elif p >= j + self.m + max(0, self.delta):
            val = n
        else:
            v, y = divmod(p, self.h)
            val = n - self.lo.F(self.sign * E, p - j, v, y)
        if E == self.E and self.adj:
            val += self._special(j, u, x, self.adj) - self._special(j, u, x, 0)
        return val

    def _F(self, z, x, k, j):
        if k < 0 or x < 0:
            return 0
        if k >= self.k:
            n = self.count(z)
            if x >= self.h:
                return int(z == self.Z and x < self.h + self.adj)
            return n - int(z == self.Z and x >= self.h + self.adj)
        if self.lo is None:
            return self._base_F(z, x, k, j)
        if x >= self.h:
            r = self.end if self.op else self.k - 1 - self.end
            return int(
                z == self.Z
                and x < self.h + self.adj
                and (r, self.insert + x - self.h) <= (k, j)
            )
        u = k if self.op else self.k - 1 - k
        E = z - u
        e = self.sign * (z - self.beta)
        a = u * self.h + x - j
        if j < 0:
            a = self.m + max(0, self.delta) + 1
        elif j >= self.s - 1 + max(0, self.adj - self.delta):
            a = 0
        if a <= 0:
            partial = self.labn(E)
        elif a > self.m + max(0, self.delta):
            partial = 0
        else:
            partial = self.lo.F(self.sign * E, a - 1, u, x - 1)
        val = (
            self._earlier(z, u)
            + partial
            - self.lo.labn(e)
            + self.lo.J(e, x, self.k - 1 - k, max(-1, a - 1))
        )
        if self.adj:
            v = z - self.E
            t = v * self.h + x
            if 0 <= v < self.k and not self.start <= t < self.start + self.len:
                rank = t - self.len * (t >= self.start)
                key = v if self.op else self.k - 1 - v
                # A full rank cutoff above already included every raw cell.
                raw = j >= self.s - 1 or rank <= j
                now = rank + self.adj * (v > self.end) <= j and (
                    v != self.end or x < self.h + self.adj
                )
                if key == k:
                    val += int(now) - int(raw)
                if key < k and v == self.end and x >= self.h + self.adj:
                    val -= 1
        return val


class Stretched(_Cells):
    """Top plus array, uniform s columns. Label lengths Ks-h, once Ks-h-delta."""

    def __init__(self, k, d, g, s, h):
        if k < 3 or d * d + g * g - k * d * g > 1:
            raise ValueError("inadmissible block")
        coefficients(d, g, s, h)
        super().__init__(
            Table(k, k * d - g, d, True), k * s - h, s, s * g - d * h, True
        )


class Neighbor(Primitive):
    """Direct coordinates for a neighbor with d*h <= s*g."""

    def __init__(self, k, d, g, s, h):
        self.k, self.d, self.g = k, d, g
        self.s, self.h = s, h
        self.f = (k - 1) * (s + 1) - h
        self.t = k * d - g
        self.table = Stretched(k, d, g, s, h)
        if self.table.delta < 0:
            raise ValueError("use a neighbor from above h/s")
        self.max_gap = h + self.table.delta
        self.locate = lru_cache(maxsize=4096)(self._locate)

    def more(self, L, j, r):
        if j >= self.s:
            return 0
        if j < 0:
            return self.table.count(L)
        ell = (r - 1 - j + self.max_gap) // (self.s + 1)
        return self.table.CF(L, j, ell, r - 1 - ell)

    def active(self, L, r, j):
        j = min(self.s, j)
        lo = max(0, ceildiv(r - self.s + 1, self.s + 1))
        hi = min(self.k - 1, (r + self.max_gap) // (self.s + 1))
        G = self.table.G
        return sum(
            G(L - ell, r - ell, ell * self.s + j - 1)
            - G(L - ell, r - ell, ell * self.s - 1)
            for ell in range(lo, hi + 1)
        )

    def future(self, L, r):
        ell = (r + self.max_gap) // (self.s + 1)
        out = self.table.labels(L - min(self.k, ell + 1))
        if 0 <= ell < self.k and ell * (self.s + 1) > r:
            out += self.table.G(L - ell, r - ell, ell * self.s - 1)
        return out


@lru_cache(maxsize=16)
def _block(k, d, g, s, h):
    return Neighbor(k, d, g, s, h)


def pieces(plan):
    """Blocks of the sufficient layered budget in left-to-right order."""
    from track_bounds import admissible

    b, c = admissible(plan.k, plan.s, plan.h)
    d = plan.layered
    yield from split(plan.s, plan.h, d, ceildiv(d * c, b))


def _layer_tile(plan, index):
    """Locate an address in a layered packing, before transposition."""
    k, s, h = plan.k, plan.s, plan.h
    a, b, p, q = plan.a, plan.b, plan.p, plan.q
    size = plan.f * q + s * p
    unit = q * b
    lane, local = divmod(index, size)
    shift = 0
    for rep, d, g in pieces(plan):
        T = k * d - g
        width = T * unit + d * plan.delta
        if lane >= rep * T:
            lane -= rep * T
            shift += rep * width
            continue
        block, i = divmod(lane, T)
        shift += block * width
        if d == 1:
            # K-1 lanes, with consecutive long packets in each.
            head = i * (s + 1)
            left = shift + i * unit
            if local < head * q:
                row, col = divmod(local, q)
                return left + plan.delta + col * b, row * a, b, a
            local -= head * q
            if local < s * p:
                row, col = divmod(local, p)
                return left + col * a, head * a + row * b, a, b
            row, col = divmod(local - s * p, q)
            return left + col * b, (head + row) * a + s * b, b, a
        R = _block(k, d, g, s, h)
        x, y, w, z = R.tile(a, b, p, q, i * size + local)
        return shift + x, y, w, z
    raise ArithmeticError("invalid lane")


def tile(plan, index):
    """Read one tile of a track_bounds.Plan without expanding any block.

    The selected layered layout may differ from the old explicit expansion.
    Use this same function for every index of the certificate.
    """
    from track_bounds import Plan, Rectangle

    if type(plan) is not Plan:
        raise TypeError("expected a track_bounds.Plan")
    Plan.__post_init__(plan)
    if type(index) is not int or not 0 <= index < plan.count:
        raise IndexError("tile index out of range")
    if plan.use_rotation:
        return Plan.tile(plan, index)
    x, y, w, z = _layer_tile(plan, index)
    return Rectangle(y, x, z, w) if plan.transpose else Rectangle(x, y, w, z)


def main():
    import argparse

    from track_bounds import decide, verify

    parser = argparse.ArgumentParser(description="Read a tile of a track certificate.")
    for field in ("W", "H", "a", "b", "n", "index"):
        parser.add_argument(field, type=int)
    args = parser.parse_args()
    data = args.W, args.H, args.a, args.b, args.n
    try:
        reply = decide(*data)
        if reply is None:
            print("Inconclusive")
        elif not reply.fits:
            print("No, at most", reply.upper)
        elif not verify(*data, reply.witness):
            raise ArithmeticError("invalid witness")
        else:
            print("Yes", reply.witness)
            print(tile(reply.witness, args.index))
    except (ValueError, IndexError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
