"""Validated outer inversion on a continuous, collinear, fixed-radius disk family.

Unlike a grid search, every surviving rectangle includes its edges. Only a
strict incompatibility removes a parameter box. The enclosure is deliberately
one-sided: it can retain nonexistent solutions. See paper/certificate.tex.
"""

from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from math import comb

from .certified import centered_loss, pair_interval, power_average
from .core import Box, number
from .spread import sqrt_band


@dataclass(frozen=True)
class Region:
    family: str
    p: tuple
    h: tuple = (0, 0)

    def __post_init__(self):
        object.__setattr__(self, "p", tuple(map(number, self.p)))
        object.__setattr__(self, "h", tuple(map(number, self.h)))
        if (
            self.family not in ("one", "two")
            or len(self.p) != 2
            or len(self.h) != 2
            or not 0 < self.p[0] <= self.p[1] < 1
            or self.h[0] > self.h[1]
            or self.h[0] < 0
            or (self.family == "one" and self.h[1] != 0)
        ):
            raise ValueError("invalid parameter box")

    def halve(self, axis):
        a, b = (self.p, self.h)[axis]
        if a == b:
            raise ValueError("cannot divide a point")
        mid = (a + b) / 2
        return tuple(
            Region(self.family, part if axis == 0 else self.p, part if axis == 1 else self.h)
            for part in ((a, mid), (mid, b))
        )


@dataclass(frozen=True)
class Bound:
    center: F
    tail: F
    p_error: F
    h_error: F

    @property
    def radius(self):
        return self.tail + self.p_error + self.h_error

    def box(self, error=0):
        error = number(error)
        if error < 0:
            raise ValueError("negative error")
        return Box.around(self.center, self.radius + error)


def derivative_bounds(weights, a, region):
    """Uniform Lipschitz constants for p and h on an entire rectangle."""
    a = number(a)
    w, norm = power_average(weights)
    lo, hi = region.h
    p = region.p[1]
    if not 0 < a < lo <= hi < 1 - a:
        raise ValueError("the rectangle must contain only disjoint interior disks")
    m = a / (2 * lo - a)
    im = a * (hi + a) / (1 - hi * (hi + a))
    gamma = p * (m + 2 * im)
    if max(m, im, gamma) >= 1:
        raise ValueError("contraction not established on this box")
    d_m = 2 * a / (2 * lo - a) ** 2 / (1 - m) ** 2
    d_i = a * (1 + (hi + a) ** 2) / (1 - hi * (hi + a)) ** 2 / (1 - im) ** 2
    drive = sum(abs(c) * ((hi + a) ** n - hi**n) / n for n, c in w.items())
    d_drive = sum(abs(c) * ((hi + a) ** (n - 1) - hi ** (n - 1)) for n, c in w.items())
    b = p * drive / (1 - gamma)
    db = p * (d_drive + (d_m + 2 * d_i) * b) / (1 - gamma)
    read = (
        max(
            sum(
                2 * abs(c) * comb(n - 1, l - 1) * a**l * hi ** (n - l)
                for n, c in w.items()
                if n >= l
            )
            for l in range(1, max(w) + 1)
        )
        / norm
    )
    der = (
        F(
            max(
                sum(
                    2 * abs(c) * comb(n - 1, l - 1) * a**l * (n - l) * hi ** (n - l - 1)
                    for n, c in w.items()
                    if n > l
                )
                for l in range(1, max(w) + 1)
            )
        )
        / norm
    )
    return 2 * read * drive / (1 - gamma) ** 2, 2 * (der * b + read * db)


@lru_cache(maxsize=8192)
def _at_point(weights, a, h, p, order):
    limit = min(2 * h / a - 1, (1 / (h + a) - h) / a)
    rho = min(F(5), (1 + limit) / 2)
    return pair_interval(dict(weights), a, h, p, order=order, rho=rho)[:2]


def enclose(weights, a, region, order=5):
    a = number(a)
    w, _ = power_average(weights)
    if region.family == "one":
        l, u = [centered_loss(w, 2 * a * a, p) for p in region.p]
        return Bound((l + u) / 2, F(0), (u - l) / 2, F(0))
    d_p, d_h = derivative_bounds(w, a, region)
    mid, tail = _at_point(tuple(sorted(w.items())), a, sum(region.h) / 2, sum(region.p) / 2, order)
    return Bound(
        mid, tail, d_p * (region.p[1] - region.p[0]) / 2, d_h * (region.h[1] - region.h[0]) / 2
    )


def precondition(region, a, observations, rounds=3):
    """Analytic necessary conditions for the first two cosine powers.

    Tighten a rectangle before any multipole solve. Unknowns are not set to
    point estimates. Outward rounding bounds the growth of denominators.
    """
    a = number(a)
    lo_p, hi_p = region.p
    lo_h, hi_h = region.h
    if region.family == "one":
        return region
    if not 0 < a < lo_h <= hi_h <= F(1, 2) - a:
        return region
    scale = 10**14
    for _ in range(rounds):
        eta = 2 * hi_p * (a * a / (8 * (lo_h - a) ** 2) + 2 * a * a)
        if eta >= 1:
            break
        for weights, y, e in observations:
            w, _ = power_average(weights)
            index = [n for n in w if w[n]]
            if index not in ([1], [2]):
                continue
            if e < 0:
                raise ValueError("negative error")
            lower = (1 - eta) * max(F(0), y - e) / (4 * a * a)
            upper = (1 + eta) * (y + e) / (4 * a * a)
            l, u = (F(1), F(1)) if index == [1] else (lo_h**2 + a * a / 2, hi_h**2 + a * a / 2)
            lo_p = max(lo_p, F((lower * scale) // u, scale))
            hi_p = min(hi_p, F(-((-upper * scale) // l), scale))
            if lo_p > hi_p:
                return None
            if index == [2]:
                ll = max(lo_h**2, lower / hi_p - a * a / 2)
                uu = min(hi_h**2, upper / lo_p - a * a / 2)
                if ll > uu:
                    return None
                l0, u0 = sqrt_band(ll, uu)
                lo_h, hi_h = max(lo_h, l0), min(hi_h, u0)
    return Region("two", (lo_p, hi_p), (lo_h, hi_h))


def invert(regions, a, observations, *, resolution, order=5, max_boxes=10000):
    """Branch until predicted variation is small or the work limit is reached.

    An observation is (cosine weights, value, absolute error). On reaching a
    work limit every pending box is retained. Empty means the input model and
    observations conflict. This is a verified outer set, not a posterior.
    """
    pending, kept = list(regions), []
    obs = [(w, number(y), number(e)) for w, y, e in observations]
    resolution = number(resolution)
    if resolution <= 0 or not obs or any(e < 0 for _, _, e in obs):
        raise ValueError("positive resolution and nonempty valid observations required")
    steps = rejected = 0
    while pending and steps < max_boxes:
        cell = precondition(pending.pop(), a, obs)
        steps += 1
        if cell is None:
            rejected += 1
            continue
        impacts = [F(0), F(0)]
        for w, y, e in obs:
            pred = enclose(w, a, cell, order)
            if abs(pred.center - y) > pred.radius + e:
                rejected += 1
                break
            if abs(pred.center - y) + pred.radius > e:
                impacts = [max(impacts[0], pred.p_error), max(impacts[1], pred.h_error)]
        else:
            if max(impacts) <= resolution:
                kept.append(cell)
            else:
                pending.extend(cell.halve(int(impacts[1] > impacts[0])))
    return kept + pending, dict(
        checked=steps, excluded=rejected, unprocessed=len(pending), terminal=len(kept)
    )


def report(regions):
    """Coordinate hulls per surviving family; never merge across topologies."""
    result = {}
    for family in sorted({r.family for r in regions}):
        cells = [r for r in regions if r.family == family]
        result[family] = {
            key: (min(getattr(c, key)[0] for c in cells), max(getattr(c, key)[1] for c in cells))
            for key in ("p", "h")
        }
    return result
