"""Extract short rectangular-hole records from explicit grids.

The encoder expects a checked integral tiling and the holes in label order.
Work is polynomial in the number of supplied grids and input bit lengths.
"""

import movable_strands as ms
from phase_strands import Layout, check_layout
from waste_kernel import Grid

from hole_ports import (
    _Fields,
    _Fillings,
    _need,
    _ordered,
    _params,
    _process,
    _sweep,
    _transpose,
    read,
)


def _turn(layout):
    return Layout(
        tuple(Grid(y, x, h, w, r, c) for x, y, w, h, c, r in layout.grids),
        tuple((y, x, h, w) for x, y, w, h in layout.vacancies),
    )


def _deform(z, specs, layout, d, ordered):
    _need(check_layout(z, layout))
    _need(len(specs) == len(layout.vacancies))
    X = [0, z.W]
    Y = [0, z.H]
    for s, (x, y, w, h) in zip(specs, layout.vacancies):
        _need(s.width == w and s.height == h)
        _need((s.x is None or s.x == x) and (s.y is None or s.y == y))
        X.extend((x, x + w))
        Y.extend((y, y + h))
    updated = specs
    oldx = None
    if ordered and any(s.x is None for s in specs):
        oldx = tuple(X)
        residues = tuple(x % z.a for x in X[2::2])
        ii, _jj = _ordered(z, specs, d, _Fields(d, None), residues, oldx)
        inv = pow(z.a, -1, z.b)
        updated = []
        for k, s in enumerate(specs):
            i = 2 * k + 2
            old = X[i]
            x = old + z.a * (ii[i] - old * inv % z.b)
            updated.append(s._replace(x=x))
    temp, xs, i, j = ms._deform(z, updated, layout, X)
    if oldx is not None:
        _need(ms._order(xs) == ms._order(X))
        _need(all((u - v) % z.a == 0 for u, v in zip(X, xs)))
    t, ss = _transpose(z, specs)
    final, ys, k, l = ms._deform(t, ss, _turn(temp), Y)
    result = _turn(final)
    _need(check_layout(z, result))
    return result, xs, ys, (i, j), (k, l), oldx


class _Trace:
    def __init__(self, z, specs, layout, d, ordered):
        self.z = z
        self.layout, self.xs, self.ys, self.rx, self.ry, self.oldx = _deform(
            z, specs, layout, d, ordered
        )
        self.f = self.layout.grids
        self.v = self.layout.vacancies
        self.xcuts = sorted({t for x, y, w, h, c, r in self.f for t in (x, x + w * c)})
        self._cache = {}
        extra = set()
        for right, bottom, top, old, new in _sweep(z, self.v):
            for low, high, left in old:
                fillings = _Fillings(z, high - low).count
                if fillings >= 2:
                    cuts = self.transfers(left, right, low, high)
                    if cuts:
                        if fillings == 2:
                            extra.update((cuts[0], cuts[-1]))
                        else:
                            extra.update(cuts)
        self.extra = tuple(sorted(extra))

    def counts(self, x, low, high):
        out = [0, 0]
        for X, Y, w, h, c, r in self.f:
            if X <= x < X + w * c:
                lo, hi = max(low, Y), min(high, Y + h * r)
                if lo < hi:
                    _need((lo - Y) % h == (hi - Y) % h == 0)
                    out[int(w == self.z.a)] += (hi - lo) // h
        return tuple(out)

    def bands(self, x, low, high):
        key = x, low, high
        if key not in self._cache:
            self._cache[key] = self._bands(x, low, high)
        return self._cache[key]

    def _bands(self, x, low, high):
        through = []
        for X, Y, w, h, c, r in self.f:
            if X < x < X + w * c and (x - X) % w:
                through.append((Y, Y + h * r))
        sides = []
        for X, Y, w, h in self.v:
            if X < x < X + w:
                through.append((Y, Y + h))
            if x in (X, X + w):
                sides.append((Y, Y + h))
        ans = []
        lo = low
        for y, t in sorted(through) + [(high, high)]:
            if t <= low or y >= high and t != high:
                continue
            hi = min(y, high)
            _need(lo <= hi)
            if lo < hi and (
                any(a < hi and b > lo for a, b in sides)
                or self.counts(x - 1, lo, hi) != self.counts(x, lo, hi)
            ):
                ans.append((lo, hi))
            lo = t
        return tuple(ans)

    def transfers(self, left, right, low, high):
        return tuple(
            x for x in self.xcuts if left < x < right and self.bands(x, low, high)
        )


def encode(z, specs, layout, *, budget=None, ordered=False):
    """A verified binary certificate, or ValueError for an unsupported layout."""
    _, d = _params(z, specs, budget)
    source = _Trace(z, specs, layout, d, ordered)
    word, _, _ = _process(z, specs, None, budget, source)
    _need(read(z, specs, word, budget=budget) is not None, "replay after clipping")
    return word
