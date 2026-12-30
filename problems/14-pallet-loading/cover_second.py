"""Direct queries in the layouts attaining the second short-cover bound."""

from functools import lru_cache
from math import comb, gcd

from track_index import Primitive, ceildiv, first, step_hist
from track_stretch import Stretched


def _ramp(H, Z, r, k, t):
    """Sum (t-X+1)_+ over floor(iZ/H) plus r independent digits below k."""
    if t < 0:
        return 0
    return sum(
        (-1) ** j * comb(r, j) * step_hist(H, Z, r + 1, t - j * k) for j in range(r + 1)
    )


class SecondReader(Primitive):
    """One auxiliary block of D labels and (K+1)D-G colors."""

    def __init__(self, k, f, s, D, G):
        self.k, self.f, self.s = k, f, s
        self.R = f - 1
        self.Z = k - 2
        self.e = (k - 1) * self.R - s
        self.H = self.R - self.e
        self.J = f - k * self.e
        assert k >= 3 and 0 < self.J < self.H
        self.colors = (k + 1) * D - G
        self.t = (k - 1) * self.colors
        self.d = (k - 2) * self.colors + D
        self.table = Stretched(k + 1, D, G, self.H, self.J)
        assert self.table.delta >= 0
        self.offset = self.table.delta if self.table.start < self.H else 0
        self.M = (k + 1) * self.H
        self.prefix = lru_cache(maxsize=4096)(self._prefix)
        self.locate = lru_cache(maxsize=2048)(self._locate)

    def _prefix(self, z):
        """Sum of all color-population prefixes through z."""
        k = self.k + 1
        ans = 0
        for (H, Z, r, a, sign), weight in self.table.levels.col.items():
            if sign > 0:
                val = _ramp(H, Z, r, k, z - a)
            else:
                limit = a + r * (k - 1) - z
                moments = ((H - 1) * (Z - 1) + gcd(H, Z) - 1 + H * r * (k - 1)) // 2
                val = (k**r) * (moments - H * (limit - 1)) + _ramp(
                    H, Z, r, k, limit - 2
                )
            ans += weight * val
        return ans

    def cut(self, z):
        return self.prefix(z + self.Z) - self.prefix(z - 1)

    def _locate(self, i):
        assert 0 <= i < self.t
        t = self.table
        z = first(t.bot - self.Z, t.top + 1, lambda x: self.cut(x) > i)
        return z, i - self.cut(z - 1), self.population(z)

    def population(self, z):
        return self.table.cut(z + self.Z) - self.table.cut(z - 1)

    def more(self, z, j, r):
        """Lanes in physical layer z whose j-th long job starts before round r."""
        if j >= self.s or r <= j:
            return 0
        if j < 0 or r > j + self.f:
            return self.population(z)
        i, x = divmod(j, self.R)
        t = self.table
        ans = t.cut(z + self.Z) - t.cut(z + i)
        if x < self.H:
            low = self.H + 1 - i * self.e - self.J
            if r > j + low:
                ans += t.CF(z + i, x, i + 1, r - 2)
            else:
                ans += t.CF(z + i, x, i, self.M)
        return ans

    def active(self, z, r, j):
        """Long jobs active in this layer and round, of rank below j."""
        j = min(self.s, j)
        val = 0
        if 0 <= r < j:
            val += self.more(z, r, r + 1)
        if 0 <= r - self.f < j:
            val += self.population(z) - self.more(z, r - self.f, r)
        t = self.table
        lo = max(0, ceildiv(r, self.H) - 2)
        hi = min(self.Z, (r - 1 + self.J + self.offset) // self.H - 1)
        for i in range(lo, hi + 1):
            width = min(self.H, max(0, j - i * self.R))
            start = (i + 1) * self.H
            val += t.G(z - 1, r - 1, start + width - 1) - t.G(z - 1, r - 1, start - 1)
            if self.offset and z - 1 == t.E:
                shifted = r - 1 - start + self.J
                val += int(0 <= shifted < width) - int(
                    0 <= shifted + self.offset < width
                )
        return val

    def future(self, z, r):
        """Tracks past their final layer and tracks awaiting the current run."""
        t = self.table
        done = self.prefix(z + self.Z - 2) - self.prefix(z - 2) + t.labels(z - 3)
        h = min(self.Z + 1, max(1, ceildiv(r, self.R)))
        ordinary = t.cut(z + self.Z - 1) - t.cut(z + h - 2)
        i = (r - 1) // self.R
        if 1 <= i <= self.Z:
            x = r - 1 - i * self.R
            if x < self.H:
                ordinary += t.CF(z + i - 1, x, i, self.M)
        middle = t.G(z - 1, r - 1, self.H - 1)
        if z - 1 == t.E and self.H - self.J - self.offset < r <= self.H - self.J:
            middle += 1
        final = t.labn(z - 2)
        x = self.H + r - (self.s + self.f)
        if x >= 0:
            last = z - 2 + self.k
            final -= t.count(last) - t.CF(last, x, self.k - 1, self.M)
        return done + ordinary + middle + final
