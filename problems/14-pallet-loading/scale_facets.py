"""Short lists preserving all modular orientation splits.

The polygon uses real nonnegative counts and exact orientation caps.
A reversible change may need a limiting ratio. To turn an empty integer
interval into a certificate with strictly admissible ratios, use
equivalent_scales.exclusion or scale_bounds.positive_pair.
"""
from dataclasses import dataclass
from fractions import Fraction as Q

from scale_bounds import Inequality, _board, _caps, _interval, _rules


@dataclass(frozen=True)
class Polygon:
    """Intersection in the nonnegative quadrant. Counts may be rational."""

    caps: tuple[int, int] | None
    rows: tuple[Inequality, ...]

    def allows(self, k, l):
        if k < 0 or l < 0:
            return False
        if self.caps is not None and (k > self.caps[0] or l > self.caps[1]):
            return False
        return all(row.h*k + row.v*l <= row.bound for row in self.rows)

    def orientations(self, n):
        if type(n) is not int or n <= 0:
            raise ValueError("expected a positive integer total")
        lo, hi, _ = _interval(self.caps or (n, n), n, self.rows)
        return (lo, hi) if lo <= hi else None


def _essential(caps, rows):
    """Upper envelope of normalized prices on 0 <= k/(k+l) <= 1."""
    lines = []
    if caps:
        h, v = caps
        lines.extend([(Q(1, h), Q(0), None), (-Q(1, v), Q(1, v), None)])
    for row in rows:
        if row.h > 0 and row.v > 0:
            lines.append((Q(row.h-row.v, row.bound), Q(row.v, row.bound), row))
        elif caps is None:
            raise ArithmeticError("zero price without orientation caps")

    # Equal slopes are sorted highest first. Consecutive switches must
    # occur in strictly increasing order, even outside [0,1].
    lines.sort(key=lambda line: (line[0], -line[1]))
    hull = []
    for m, b, row in lines:
        if hull and m == hull[-1][0]:
            continue
        switch = None
        while hull:
            p, c, _, start = hull[-1]
            switch = (c-b) / (m-p)
            if start is None or switch > start:
                break
            hull.pop()
        hull.append((m, b, row, switch))

    for i, (_, _, row, start) in enumerate(hull):
        if start is not None and start >= 1:
            break
        if row is not None and (i+1 == len(hull) or hull[i+1][3] > 0):
            yield row


def polygon(A, B, u, v, *, reversible=False):
    """Compute the real modular polygon, independent of the requested n.

    The first count is for the longer input side horizontal. In reversible
    mode the only rows are equivalences or their limits. In particular no
    extra orientation cap is assumed in that case.
    """
    W, H, a, b = dims = _board(A, B, u, v)
    if min(W, H) < b or type(reversible) is not bool:
        raise ValueError("expected both orientations and a Boolean flag")
    if reversible:
        from equivalent_scales import _closure
        return Polygon(None, tuple(_essential(None, _closure(*dims))))
    caps = _caps(*dims)
    return Polygon(caps, tuple(_essential(caps, _rules(*dims))))


def equivalences(A, B, u, v):
    """At most thirteen admissible rows valid for all *integer* totals.

    The real polygon can use limiting vertices outside the open domain.
    Moving them preserves the integer points and may change the real polygon.
    """
    from equivalent_scales import _interior
    from scale_bounds import inequality
    W, H, a, b = _board(A, B, u, v)
    N = W*H//(a*b)+1
    limiting = polygon(A, B, u, v, reversible=True)
    if len(limiting.rows) > 13:
        raise ArithmeticError("too many essential equivalence rows")
    inside = (_interior(W, H, a, b, N, row.scale) for row in limiting.rows)
    return Polygon(None, tuple(inequality(A, B, u, v, s) for s in inside))
