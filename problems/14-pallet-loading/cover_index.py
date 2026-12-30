"""Arithmetic access to short covers in a stretched block.

Queries use the same integer layer counts as the long-track construction.
No query enumerates packets, lanes, ranks, covers or height units.
"""

from functools import lru_cache
from math import gcd

from track_index import ceildiv, first


class ShortReader:
    def __init__(self, k, f, s, d, g):
        e = (k - 1) * (f - 1) - s
        assert 1 < d <= f and 1 <= g < d and gcd(d, g) == 1
        assert 0 < e <= f - 2 and f * g <= d * e
        from track_stretch import Stretched

        self.k, self.f, self.s = k, f, s
        self.d, self.g, self.e = d, g, e
        self.t = k * d - g
        self.table = Stretched(k, d, g, f, e)
        self.locate = lru_cache(maxsize=2048)(self._locate)

    def _locate(self, i):
        assert 0 <= i < self.t
        a = self.table
        layer = first(a.bot, a.top + 1, lambda z: a.cut(z) > i)
        return layer, i - a.cut(layer - 1), a.count(layer)

    def more(self, level, j, r):
        """Number of lanes with the j-th short job strictly before round r."""
        if j >= self.f:
            return 0
        if j < 0 or j + self.s < r:
            return self.table.count(level)
        row = (r - 1 - j + self.e) // (self.f - 1)
        return self.table.CF(level, j, row, r - 1 + row)

    def previous(self, i, r):
        level, v, n = self.locate(i)
        return first(0, self.f, lambda j: self.more(level, j, r) < n - v)

    def final(self, level, r):
        """Count last-row visits active at round r after clipping."""
        if not self.s <= r < self.f + self.s:
            return 0
        return self.table.count(level) - self.table.CF(
            level, r - self.s, self.k - 2, self.k * self.f
        )

    def active(self, level, r, j):
        """Short jobs in this round with earlier-short rank below j."""
        j = min(self.f, max(0, j))
        lo = max(0, ceildiv(r - self.f + 1, self.f - 1))
        hi = min(self.k - 2, (r + self.e) // (self.f - 1))
        ans = self.final(level, r) if r - self.s < j else 0
        query = self.table.G
        for row in range(lo, hi + 1):
            ans += query(level - row, r + row, row * self.f + j - 1)
            ans -= query(level - row, r + row, row * self.f - 1)
        return ans

    def future(self, level, r):
        row = (r + self.e) // (self.f - 1)
        total = self.table.labels(level - min(self.k, row + 1))
        if row == self.k - 1:
            total += self.table.labn(level - row) - self.final(level, r)
        elif 0 <= row < self.k - 1 and row * (self.f - 1) > r:
            total += self.table.G(level - row, r + row, row * self.f - 1)
        return total

    def packet(self, i, r):
        """Return a short flag, left saving and prior short count."""
        assert 0 <= r < self.f + self.s
        level, v, n = self.locate(i)
        j = self.previous(i, r)
        total = n - self.more(level, j, r)
        earlier = self.active(level, r, j)
        same = self.active(level, r, j + 1) - earlier
        return (
            int(v >= total - same),
            self.future(level, r) + earlier + max(0, v - total + same),
            j,
        )

    def tile(self, a, b, p, q, i, index):
        """Coordinates in the block. Each lane has f*q+s*p tiles."""
        assert 0 < self.s * (b - a) < a and p * a > q * b and q > 0
        assert 0 <= index < self.f * q + self.s * p
        level, v, n = self.locate(i)

        def started(j, longs):
            return self.more(level, j, longs + j + 1) >= n - v

        ns = first(0, self.f, lambda j: not started(j, (index - (j + 1) * q) // p))
        nb = (index - ns * q) // p
        if ns < self.f and started(ns, nb):
            nb = first(0, nb + 1, lambda v: started(ns, v))
        typ, saving, seen = self.packet(i, ns + nb)
        assert seen == ns
        width, height = (b, a) if typ else (a, b)
        col = index - ns * q - nb * p
        assert 0 <= col < (q if typ else p)
        return (
            i * p * a - saving * (p * a - q * b) + col * width,
            ns * a + nb * b,
            width,
            height,
        )
