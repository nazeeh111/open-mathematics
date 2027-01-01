"""Direct tile and point access in the 3 by 4 shell family of Section 6.

Dimensions A,B,u,v may contain an arbitrarily large common tile scale.
A ValueError means that the data are outside this reader's domain.
"""

from math import gcd


def _valid(test):
    if not test:
        raise ValueError("outside the shell reader's domain")


def _count(r):
    return 12 * r * r + 8 * r + 1


def _first(q, predicate):
    # Least successful r in [0,q]. The predicate is increasing.
    lo, hi = -1, q
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if predicate(mid):
            hi = mid
        else:
            lo = mid
    return hi


def _swap(x, y, w, h):
    return y, x, h, w


class ShellPacking:
    """An optimum for a recognized board. Ranks start at zero."""

    def __init__(self, A, B, u, v):
        _valid(all(type(i) is int and i > 0 for i in (A, B, u, v)))
        self.A, self.B = A, B
        self.g = g = gcd(u, v)
        _valid(sorted((u // g, v // g)) == [3, 4])
        self.swapped = A < B
        H, W = sorted((A // g, B // g))
        q, r = divmod(W - 5, 12)
        _valid(r == 0 and q >= 2 and q % 2 == 0 and H == 12 * q + 3)
        self.W, self.H, self.q = W, H, q
        self.capacity = _count(q)

    def _panel(self, r):
        depth = self.q - r
        return 4 * depth, 4 * ((3 * depth) // 2), 12 * r + 5, 12 * r + 3

    def _grids(self, r):
        # Grid entries give the lower corner, tile width and height,
        # number of columns and number of rows.
        x, y, w, h = self._panel(r)
        if not r:
            yield x, y, 4, 3, 1, 1
            return
        k = 1 + (self.q - r) % 2
        yield x, y, 4, 3, 1, 4 * r + 1
        yield x + w - 4, y, 4, 3, 1, 4 * r + 1
        yield x + w - 8, y + 4 * k, 4, 3, 1, 4 * r - 3
        yield x + 4, y, 3, 4, 4 * r - 1, k
        yield x + 4, y + 4 * k + h - 12, 3, 4, 4 * r - 1, 3 - k

    def tile(self, rank):
        """Return the lower left corner followed by tile width and height."""
        _valid(type(rank) is int and 0 <= rank < self.capacity)
        r = _first(self.q, lambda j: _count(j) > rank)
        slot = rank - (_count(r - 1) if r else 0)
        for x, y, w, h, columns, rows in self._grids(r):
            if slot < columns * rows:
                j, i = divmod(slot, columns)
                out = tuple(self.g * t for t in (x + w * i, y + h * j, w, h))
                return _swap(*out) if self.swapped else out
            slot -= columns * rows
        raise ArithmeticError("shell count")

    def covering(self, x, y):
        """Return the rank covering an integer cell, or None if vacant."""
        _valid(
            type(x) is int and type(y) is int and 0 <= x < self.A and 0 <= y < self.B
        )
        i, j = x // self.g, y // self.g
        if self.swapped:
            i, j = j, i
        if i >= self.W or j >= self.H:
            return None

        def inside(r):
            a, b, w, h = self._panel(r)
            return a <= i < a + w and b <= j < b + h

        r = _first(self.q, inside)
        rank = _count(r - 1) if r else 0
        for a, b, w, h, columns, rows in self._grids(r):
            c, t = (i - a) // w, (j - b) // h
            if 0 <= c < columns and 0 <= t < rows:
                return rank + t * columns + c
            rank += columns * rows
        if r == 0 and i == 4 * (self.q + 1):
            return None
        raise ArithmeticError("uncovered shell cell")


def decide(A, B, u, v, n):
    """Exact answer on the stated family only, with positive inputs."""
    _valid(type(n) is int and n > 0)
    return n <= ShellPacking(A, B, u, v).capacity
