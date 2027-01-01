"""Rigorous flux intervals for a rod of unit length with one extra unit of storage.

The strip inequality in paper/thermal.tex covers arbitrary piecewise continuous
nonnegative excess densities within the specified slots. No numerical solution
or nominal profile is required for gap measurements.
"""

from __future__ import annotations

from fractions import Fraction as F

from .core import Box, Experiment, Instrument, number
from .excursion import Excursion


def _count(n):
    if type(n) is not int or n < 2:
        raise ValueError("at least two slots required")


def slot(n, j):
    """Return the j-th closed slot of width 1/(2n). Slots start at 1."""
    _count(n)
    if type(j) is not int or not 1 <= j <= n:
        raise ValueError("unknown slot")
    return F(4 * j - 3, 4 * n), F(4 * j - 1, 4 * n)


def tail_range(n, j, position, *, median_known=False):
    """Enclose excess heat capacity to the right of the sensor."""
    x = number(position)
    if not 0 <= x <= 1:
        raise ValueError("sensor must lie on the rod")
    a, b = slot(n, j)
    if x <= a:
        return F(1), F(1)
    if x >= b:
        return F(0), F(0)
    if median_known:
        center = (a + b) / 2
        if x == center:
            return F(1, 2), F(1, 2)
        return (F(1, 2), F(1)) if x < center else (F(0), F(1, 2))
    return F(0), F(1)


def flux_box(n, j, position, step, noise=0, *, median_known=False):
    """Enclose raw flux with the given *absolute* readout error."""
    s, x, eps = map(number, (step, position, noise))
    if s < 0 or eps < 0:
        raise ValueError("negative step or error")
    p, q = tail_range(n, j, x, median_known=median_known)
    return Box(max(0, s * (1 - x + p) - 4 * s * s) - eps, s * (1 - x + q) + eps)


def sensors(n, *, median_known=False):
    _count(n)
    positions = {f"gap{i}": F(i, n) for i in range(1, n)}
    if median_known:
        positions.update({f"mid{i}": F(2 * i - 1, 2 * n) for i in range(1, n + 1)})
    return positions


def rod_instrument(n=7, step="1/128", ratio="1/8", *, median_known=False):
    """A finite certified menu. Each independent scalar shot costs one."""
    s, gamma = number(step), number(ratio)
    if s < 0 or gamma < 0:
        raise ValueError("negative step or error")
    loc = sensors(n, median_known=median_known)
    reports = {str(j): str(j) for j in range(1, n + 1)}
    tests = []
    for name, x in loc.items():
        tests.append(
            Experiment(
                name,
                1,
                {
                    j: flux_box(n, int(j), x, s, s * gamma, median_known=median_known)
                    for j in reports
                },
            )
        )
    return Instrument(reports, tests)


def rod_slopes(n=7, *, median_known=True):
    """Exact slope model on the gap menu, with optional known medians."""
    loc = sensors(n, median_known=median_known)
    reports = {str(j): str(j) for j in range(1, n + 1)}
    slopes = {
        name: {j: 1 - x + tail_range(n, int(j), x, median_known=median_known)[0] for j in reports}
        for name, x in loc.items()
    }
    return Excursion(reports, dict.fromkeys(reports, 0), slopes)
