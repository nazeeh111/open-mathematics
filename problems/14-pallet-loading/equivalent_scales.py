"""Modular bounds when fitting profiles must be preserved in both directions.

The inputs use the original positive lengths. A Scale with reverse=False
takes the shorter tile edge as the unit, even if it was supplied second.
All quantities are exact. Both orientations must fit.
"""
from dataclasses import dataclass
from fractions import Fraction as Q
from math import floor, lcm

from scale_bounds import (_board, _interval, _pairs, _pieces, _rule, _scale,
                          Scale, verify_pair)
from three import floor_hull


def ratios(D, a, b):
    """Open interval of all ratios b'/a' with the original fitting profile."""
    if not all(type(x) is int and x > 0 for x in (D, a, b)) or D < max(a, b):
        raise ValueError("expected a positive wall fitting both sides")
    end = D // b
    fits = floor_hull(-b, D, a, end)
    # Negative of the smallest excluded intercept at each slope j.
    misses = (*floor_hull(b, -D-1, a, end), (end+1, 0))
    lo, hi = Q(0), Q(D//a+1)
    for j, i in fits:
        for r, s in misses:
            # i + j*t < -s + r*t.
            if r > j:
                lo = max(lo, Q(i+s, r-j))
            if r < j:
                hi = min(hi, Q(i+s, r-j))
    if not lo < Q(b, a) < hi:
        raise ArithmeticError("the original profile was excluded")
    return lo, hi


def _dimensions(A, B, u, v, n=1):
    W, H, a, b = _board(A, B, u, v, n)
    if min(W, H) < b:
        raise ValueError("requires both orientations")
    return W, H, a, b


def _clip(D, a, b, low, high):
    count = 0
    for i, j, left, right in _pieces(D, a, b, high):
        x, y = max(left, low), min(right, high)
        if x < y:
            count += 1
            if count > 2:
                raise ArithmeticError("more than one bend in the equivalence interval")
            yield i, j, x, y


@dataclass(frozen=True)
class Common:
    """An exact infimum, a minimizing point in the closure, and attainment."""

    value: Q
    point: Scale
    attained: bool


def common(A, B, u, v):
    """Minimize the unrounded common bound in the closure. Check attainment."""
    W, H, short, long = _dimensions(A, B, u, v)
    best = None
    for reverse, a, b in ((False, short, long), (True, long, short)):
        x0, x1 = ratios(W, a, b)
        y0, y1 = ratios(H, a, b)
        low, high = max(x0, y0), min(x1, y1)
        xs = list(_clip(W, a, b, low, high))
        ys = list(_clip(H, a, b, low, high))
        i = j = 0
        while i < len(xs) and j < len(ys):
            p, q, x, X = xs[i]
            r, s, y, Y = ys[j]
            left, right = max(x, y), min(X, Y)
            if left < right:
                trials = [left, right, (left+right)/2]
                # Both walls stay in their first unit interval, so there
                # is only one possible change of the modular formula.
                if q+s:
                    t = Q(W//a + H//a + 1 - p - r, q+s)
                    if left < t < right:
                        trials.append(t)
                for t in trials:
                    z, d = t.numerator, t.denominator
                    scale = _scale(reverse, t, t)
                    rule = _rule(scale, p*d+q*z, r*d+s*z)
                    val = Q(rule.bound, rule.h)
                    interior = low < t < high
                    if best is None or (val, not interior) < (best.value, not best.attained):
                        best = Common(val, scale, interior)
            i += X <= Y
            j += Y <= X
    return best


def _closure(W, H, short, long):
    for reverse, a, b in ((False, short, long), (True, long, short)):
        xs = list(_clip(W, a, b, *ratios(W, a, b)))
        ys = list(_clip(H, a, b, *ratios(H, a, b)))
        seen = set()
        for xp in xs:
            p, q = xp[:2]
            for yp in ys:
                r, s = yp[:2]
                for z, w in _pairs(xp, yp):
                    scale = _scale(reverse, z, w)
                    if scale not in seen:
                        seen.add(scale)
                        yield _rule(scale, p*scale.dx + q*scale.x,
                                    r*scale.dy + s*scale.y)


def _interior(W, H, a, b, n, scale):
    """Move a limiting test inward, keeping every strict failure at total n."""
    if scale.reverse:
        a, b = b, a
    z, w = scale.ratios()
    x0, x1 = ratios(W, a, b)
    y0, y1 = ratios(H, a, b)
    if x0 < z < x1 and y0 < w < y1:
        return scale
    original = Q(b, a)
    d = lcm(scale.dx, scale.dy)
    eps = Q(1, (1+2*(W+H+n+2)**3)*d)
    return _scale(scale.reverse, z+eps*(original-z), w+eps*(original-w))


def rounded(A, B, u, v):
    """The minimum integer common bound and a strictly admissible scale."""
    z = common(A, B, u, v)
    ans = floor(z.value)
    if z.attained:
        return ans, z.point
    return ans, _interior(*_dimensions(A, B, u, v), ans+1, z.point)


def orientations(A, B, u, v, n):
    """Interval of integer splits surviving every independent equivalence."""
    dims = _dimensions(A, B, u, v, n)
    lo, hi, _ = _interval((n, n), n, _closure(*dims))
    return (lo, hi) if lo <= hi else None


def exclusion(A, B, u, v, n):
    """Return one or two strictly admissible equivalences, or None."""
    dims = _dimensions(A, B, u, v, n)
    lo, hi, pair = _interval((n, n), n, _closure(*dims))
    if lo <= hi:
        return None
    return tuple(_interior(*dims, n, s) for s in pair)


def verify(A, B, u, v, n, pair):
    """Check an explicit rejection without optimizing over equivalences."""
    W, H, short, long = _dimensions(A, B, u, v, n)
    if not verify_pair(A, B, u, v, n, pair):
        return False
    for s in pair:
        a, b = (long, short) if s.reverse else (short, long)
        for t, D in zip(s.ratios(), (W, H)):
            low, high = ratios(D, a, b)
            if not low < t < high:
                return False
    return True
