"""Optimal Barnes bounds over rational changes of the two tile lengths.

All functions take the original board and tile dimensions, without
exchanging board axes. The horizontal tile has the longer side along
the first axis. Ratios, supports and inequalities are exact. A failed
exclusion is not a packing certificate.
"""

from dataclasses import dataclass
from fractions import Fraction as Q
from math import ceil, floor

from cyclic import normalized
from three import floor_hull


@dataclass(frozen=True)
class Scale:
    """Keep the short side at 1, or the long side if reverse is True.

    The other side is x/dx on the first axis and y/dy on the second.
    A zero ratio denotes a limiting inequality.
    """

    reverse: bool
    x: int
    dx: int
    y: int
    dy: int

    def ratios(self):
        return Q(self.x, self.dx), Q(self.y, self.dy)


@dataclass(frozen=True)
class Inequality:
    """h * horizontal_count + v * vertical_count <= bound."""

    h: int
    v: int
    bound: int
    scale: Scale

    def restrict(self, n, lo, hi):
        delta = self.h - self.v
        slack = self.bound - self.v * n
        if delta > 0:
            hi = min(hi, slack // delta)
        elif delta < 0:
            lo = max(lo, -(slack // -delta))
        elif slack < 0:
            return 1, 0
        return lo, hi


def _board(A, B, u, v, n=1):
    W, H, a, b, _ = normalized(A, B, u, v, n)
    return W, H, min(a, b), max(a, b)


def _caps(W, H, a, b):
    return (W // b) * (H // a), (W // a) * (H // b)


def _scale(reverse, z, w):
    return Scale(reverse, z.numerator, z.denominator, w.numerator, w.denominator)


def _rule(scale, X, Y):
    """Wall lengths in units 1/dx and 1/dy, respectively."""
    r, s = X % scale.dx, Y % scale.dy
    bound = X * Y - min(r * s, (scale.dx - r) * (scale.dy - s))
    h, v = scale.x * scale.dy, scale.y * scale.dx
    if scale.reverse:
        h, v = v, h
    return Inequality(h, v, bound, scale)


def inequality(A, B, u, v, scale):
    """Compute a single bound directly from the five fields of a scale."""
    W, H, a, b = _board(A, B, u, v)
    if not (type(scale) is Scale and type(scale.reverse) is bool
            and all(type(y) is int for y in (scale.x, scale.dx, scale.y, scale.dy))
            and min(scale.x, scale.y) >= 0 and min(scale.dx, scale.dy) > 0):
        raise ValueError("invalid scale")
    if scale.reverse:
        a, b = b, a
    X = max(p * scale.dx + q * scale.x for q, p in floor_hull(-b, W, a, W // b))
    Y = max(p * scale.dy + q * scale.y for q, p in floor_hull(-b, H, a, H // b))
    return _rule(scale, X, Y)


def _pieces(W, a, b, limit=None):
    """Yield (intercept, slope, left, right) of the support function.

    Without a limit we need only the pieces before the last change.
    """
    points = floor_hull(-b, W, a, W // b)
    left = Q(0)
    for (q, p), (r, t) in zip(points, points[1:]):
        right = Q(p - t, r - q)
        if right > left:
            yield p, q, left, right
        left = right
    if limit is not None:
        q, p = points[-1]
        yield p, q, left, limit
    elif not left:
        q, p = points[-1]
        yield p, q, left, left


def _edge(p, q, lo, hi, other):
    """First and last interior candidates with integral wall sum."""
    if q:
        base = p + other
        i, j = floor(base + q * lo) + 1, ceil(base + q * hi) - 1
        if i <= j:
            yield (i - base) / q
            if i != j:
                yield (j - base) / q


def _pairs(xp, yp):
    p, q, lo, hi = xp
    r, s, low, high = yp
    for z in (lo, hi):
        for w in (low, high):
            yield z, w
        for w in _edge(*yp, p + q * z):
            yield z, w
    for w in (low, high):
        for z in _edge(*xp, r + s * w):
            yield z, w


def _rules(W, H, a, b):
    for reverse, unit, other in ((False, a, b), (True, b, a)):
        xs = list(_pieces(W, unit, other))
        ys = list(_pieces(H, unit, other))
        seen = set()
        for xp in xs:
            p, q = xp[:2]
            for yp in ys:
                r, s = yp[:2]
                for z, w in _pairs(xp, yp):
                    scale = _scale(reverse, z, w)
                    if scale in seen:
                        continue
                    seen.add(scale)
                    yield _rule(scale, p * scale.dx + q * scale.x,
                                r * scale.dy + s * scale.y)


def _interval(caps, n, rules):
    h, v = caps
    lo, hi = max(0, n - v), min(n, h)
    low = high = None
    if lo <= hi:
        for rule in rules:
            left, right = rule.restrict(n, lo, hi)
            if left > lo:
                lo, low = left, rule.scale
            if right < hi:
                hi, high = right, rule.scale
            if lo > hi:
                if rule.h == rule.v:
                    return 1, 0, (rule.scale,)
                break
    return lo, hi, tuple(s for s in (low, high) if s is not None)


def _easy(W, H, a, b):
    return a == b or min(W, H) < b


def orientations(A, B, u, v, n):
    """Inclusive interval of horizontal counts surviving every scale.

    None means excluded. For squares the two orientation labels are
    interchangeable, and the area limit is exact.
    """
    dims = _board(A, B, u, v, n)
    W, H, a, b = dims
    if a == b:
        return (0, n) if n <= W * H else None
    lo, hi, _ = _interval(_caps(*dims), n, _rules(*dims))
    return None if lo > hi else (lo, hi)


def exclusion(A, B, u, v, n):
    """Return at most two scales proving rejection, or None if undecided.

    The verifier always applies the orientation caps, or the single
    aggregate grid bound for squares. An empty tuple asks for just
    these tests. Use positive_pair for stand-alone positive probes.
    """
    dims = _board(A, B, u, v, n)
    W, H, a, b = dims
    if a == b:
        return () if W * H < n else None
    h, vcap = caps = _caps(*dims)
    if n <= max(h, vcap):
        return None
    if n > h + vcap:
        return ()
    if n * a * b > W * H:
        return (Scale(False, b, a, b, a),)
    lo, hi, proof = _interval(caps, n, _rules(*dims))
    return proof if lo > hi else None


def verify(A, B, u, v, n, proof):
    """Check a NO certificate without a search for scales or orientations."""
    dims = _board(A, B, u, v, n)
    if type(proof) is not tuple or len(proof) > 2:
        return False
    try:
        rules = [inequality(A, B, u, v, s) for s in proof]
    except ValueError:
        return False
    W, H, a, b = dims
    if a == b:
        return n > W * H
    lo, hi, _ = _interval(_caps(*dims), n, rules)
    return lo > hi


def positive_pair(A, B, u, v, n):
    """Return one or two positive scales, or None if there is no rejection.

    Both orientations must fit. No implicit cap is needed for these probes.
    """
    W, H, a, b = _board(A, B, u, v, n)
    if min(W, H) < b:
        raise ValueError("requires both orientations")
    M = W * H
    probes = [Scale(False, M, 1, 1, 1), Scale(False, 1, 1, M, 1)]
    proof = exclusion(A, B, u, v, n)
    if proof is None:
        return None
    if a == b:
        return (Scale(False, 1, 1, 1, 1),)
    probes.extend(s for s in proof if s.x and s.y)
    rules = (inequality(A, B, u, v, s) for s in probes)
    lo, hi, pair = _interval((n, n), n, rules)
    if lo <= hi:
        raise ArithmeticError("cap replacement failed")
    return pair


def verify_pair(A, B, u, v, n, pair):
    """Use only the two explicitly supplied positive tests and 0 <= k <= n."""
    _board(A, B, u, v, n)
    if type(pair) is not tuple or not 1 <= len(pair) <= 2:
        return False
    try:
        rules = [inequality(A, B, u, v, z) for z in pair]
    except ValueError:
        return False
    if not all(z.x > 0 and z.y > 0 for z in pair):
        return False
    lo, hi, _ = _interval((n, n), n, rules)
    return lo > hi


def upper(A, B, u, v):
    """Largest total passing all independent-axis inequalities."""
    dims = _board(A, B, u, v)
    W, H, a, b = dims
    caps = _caps(*dims)
    lo = max(caps)
    hi = min(sum(caps), W * H // (a * b))
    if _easy(*dims) or lo == hi:
        return lo
    rules = tuple(_rules(*dims))
    # Tight boards often pass at the area floor. The gap between either
    # grid cap and that floor can have thousands of bits.
    left, right, _ = _interval(caps, hi, rules)
    if left <= right:
        return hi
    hi -= 1
    while lo < hi:
        n = (lo + hi + 1) // 2
        left, right, _ = _interval(caps, n, rules)
        if left <= right:
            lo = n
        else:
            hi = n - 1
    return lo


def _minimum_sum(p, q, r, s, lo, hi):
    """Best ratio t=k/(q+s) with k integral on this piece, or None."""
    T = q + s
    if not q or not s:
        return None
    i, j = ceil(lo * T), floor(hi * T)
    if i > j:
        return None

    def num(k):
        m = q * k % T
        return (p * T + q * k) * (r * T + s * k) - m * (T - m)

    def increasing(k):
        return k * num(k + 1) >= (k + 1) * num(k)

    # k can have thousands of bits even on this final monotone piece.
    if i == j or increasing(i):
        return Q(i, T)
    if not increasing(j - 1):
        return Q(j, T)
    while i < j:
        k = (i + j) // 2
        if increasing(k):
            j = k
        else:
            i = k + 1
    return Q(i, T)


def common(A, B, u, v):
    """Best real Barnes bound and a minimizing common ratio.

    The nontrivial result is a Fraction and a Scale. For a board on
    which at most one orientation fits we give the exact count and
    None instead.
    """
    W, H, a, b = _board(A, B, u, v)
    if min(W, H) < b:
        return Q(max(_caps(W, H, a, b))), None
    limit = Q(2 * W * H)
    best = None
    for rev, unit, other in ((False, a, b), (True, b, a)):
        xs = list(_pieces(W, unit, other, limit))
        ys = list(_pieces(H, unit, other, limit))
        i = j = 0
        while i < len(xs) and j < len(ys):
            p, q, x, X = xs[i]
            r, s, y, Y = ys[j]
            left, right = max(x, y, 1 / limit), min(X, Y)
            if left <= right:
                middle = _minimum_sum(p, q, r, s, left, right)
                for t in (left, right, middle):
                    if t is None:
                        continue
                    scale = _scale(rev, t, t)
                    z, d = scale.x, scale.dx
                    rule = _rule(scale, p * d + q * z, r * d + s * z)
                    bound = Q(rule.bound, rule.h)
                    if best is None or bound < best[0]:
                        best = bound, scale
            i += X <= Y
            j += Y <= X
    return best
