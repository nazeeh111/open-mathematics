"""Recover a conductivity spread interval directly from six noisy power readings.

Use unit-normalized C1, S1, C2 and their three pairwise sums divided by sqrt(2).
All comparisons are rational and the ends of square roots are rounded outward.
"""

from fractions import Fraction as F
from math import isqrt

from .core import number


def sqrt_band(x, y, places=12):
    if x < 0 or x > y or places < 0:
        raise ValueError("invalid squared interval")
    m = 10**places
    return (F(isqrt((x * m * m) // 1), m), F(isqrt((y * m * m) // 1) + 1, m))


def spread(readings, error):
    """Enclose the Schur complement divided by mean dipole power.

    Raises if the measured matrix cannot have a positive dipole block or if
    the measured errors do not certify its invertibility. Never clip a negative
    or ambiguous denominator into a spurious precision statement.
    """
    x, y, z, xy, xz, yz = map(number, readings)
    e = number(error)
    if e < 0:
        raise ValueError("negative reading error")
    off = abs(xy - (x + y) / 2) + 2 * e
    small, large = min(x, y) - e - off, max(x, y) + e + off
    if small <= 0:
        raise ValueError("inconclusive dipole denominator")
    b = [abs(xz - (x + z) / 2), abs(yz - (y + z) / 2)]
    low = sum(max(F(0), v - 2 * e) ** 2 for v in b)
    high = sum((v + 2 * e) ** 2 for v in b)
    mean = (x + y) / 2
    left = max(F(0), z - e - high / small) / (mean + e)
    right = (z + e - low / large) / (mean - e)
    if right < left:
        raise ValueError("readings incompatible with positive response")
    return left, right


def variance_interval(measured, eta):
    eta = number(eta)
    if not 0 <= eta < 1:
        raise ValueError("perturbation bound must be below one")
    lo, hi = measured
    return lo * (1 - eta) / (1 + eta), hi * (1 + eta) / (1 - eta)


def recover_pair(readings, error, *, radius, separation, p_limits, rival_radius):
    """Assumes the entire support in the reference half-disk.

    separation bounds the half-spacing h. p_limits bounds the polarization of
    two equal disks. Their midpoint and direction need not be known. A single
    competitor has arbitrary positive contrast and radius <= rival_radius.
    """
    a, r, (h0, h1), (p0, p1) = (
        number(radius),
        number(rival_radius),
        tuple(map(number, separation)),
        tuple(map(number, p_limits)),
    )
    if not (0 < a < h0 <= h1 and 0 < p0 <= p1 <= 1 and 0 < r <= F(1, 2)):
        raise ValueError("invalid geometry or contrast ranges")
    measured = spread(readings, error)
    slo, _ = variance_interval(measured, 2 * r * r)
    # All single round disks also have isotropic dipole response.
    x, y, _, xy, _, _ = map(number, readings)
    e = number(error)
    single_possible = slo <= r * r / 2 and max(x, y, xy) - min(x, y, xy) <= 2 * e
    h_min, h_max = h0, h1
    possible = True
    for _ in range(4):
        eta = 2 * p1 * (a * a / (8 * (h_min - a) ** 2) + 2 * a * a)
        lo, hi = variance_interval(measured, eta)
        s = max(h_min * h_min, lo - a * a / 2)
        t = min(h_max * h_max, hi - a * a / 2)
        if s > t:
            possible = False
            break
        h_min, h_max = sqrt_band(s, t)
        h_min, h_max = max(h_min, h0), min(h_max, h1)
    out = {
        "spread": measured,
        "single_not_excluded": single_possible,
        "pair_not_excluded": possible,
    }
    if possible:
        mean = (number(readings[0]) + number(readings[1])) / 2
        e = number(error)
        pl = max(p0, (mean - e) * (1 - eta) / (4 * a * a))
        pu = min(p1, (mean + e) * (1 + eta) / (4 * a * a))
        if pl <= pu:
            out.update(half_separation=(h_min, h_max), p=(pl, pu), eta=eta)
        else:
            out["pair_not_excluded"] = False
    return out
