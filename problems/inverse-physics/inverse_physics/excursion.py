"""Sharp finite slope thresholds for a limited control change.

See paper/budget.tex. Baseline vectors are exact rational labels *in the
limiting model*. For positive control steps, account for remainders and
baseline errors separately, e.g. via thermal.rod_instrument.
"""

from __future__ import annotations

from functools import lru_cache
from itertools import combinations
from math import inf
from types import MappingProxyType

from .core import Box, Experiment, Instrument, number, vector


class Excursion:
    """Scalar slopes on a finite family, with possibly overlapping acceptable reports.

    All follow-up actions cost one. Baseline data are available before the
    adaptive choices. Fixed actions are selected before the baseline arrives.
    """

    def __init__(self, reports, baseline, slopes):
        library = Instrument(reports, [])
        self.reports = library.reports
        self.worlds = library.worlds
        if set(baseline) != set(self.worlds):
            raise ValueError("baseline mismatch")
        f = {x: vector(baseline[x]) for x in self.worlds}
        if len({len(row) for row in f.values()}) != 1:
            raise ValueError("baseline dimension mismatch")
        groups = {}
        for x in self.worlds:
            groups.setdefault(f[x], []).append(x)
        self.fibers = MappingProxyType({y: tuple(xs) for y, xs in groups.items()})
        self.baseline = MappingProxyType(f)
        self.slopes = MappingProxyType(
            {
                name: MappingProxyType({x: number(z) for x, z in values.items()})
                for name, values in slopes.items()
            }
        )
        if any(set(g) != set(self.worlds) for g in self.slopes.values()):
            raise ValueError("incomplete slope table")
        if any(not isinstance(e, str) or not e.strip() for e in self.slopes):
            raise ValueError("empty action name")
        distances = {number(0)}
        for xs in self.fibers.values():
            for x, z in combinations(xs, 2):
                distances.update(abs(g[x] - g[z]) for g in self.slopes.values())
        self.breakpoints = tuple(sorted(distances))
        self._cost = lru_cache(None)(self._count)

    def instrument(self, noise):
        """Exact baseline coordinates followed by a scalar slope with additive noise."""
        eta = number(noise)
        if eta < 0:
            raise ValueError("negative error")
        tests = []
        for name, g in self.slopes.items():
            boxes = {
                x: Box(self.baseline[x] + (g[x] - eta,), self.baseline[x] + (g[x] + eta,))
                for x in self.worlds
            }
            tests.append(Experiment(name, 1, boxes))
        return Instrument(self.reports, tests)

    def policy(self, noise, observed_baseline):
        """Return (instrument, initial state) ready for adaptive(), predict() and observe().

        Each observation vector starts with the same exact baseline.
        """
        y = vector(observed_baseline)
        if y not in self.fibers:
            raise ValueError("baseline inconsistent with every world")
        lab = self.instrument(noise)
        return lab, lab.subset(self.fibers[y])

    def _count(self, width, fixed):
        lab = self.instrument(width / 2)
        states = [lab.subset(xs) for xs in self.fibers.values()]
        if all(lab.accepted(s) for s in states):
            return 0
        if fixed:
            # With at least one test, reading the exact baseline alongside every
            # measurement is equivalent to receiving it once for the decoder.
            return lab.fixed().cost
        return max(lab.adaptive(s).cost for s in states)

    def count(self, noise, *, fixed=False):
        """Minimum additional count at a given slope error, including ties."""
        eta = number(noise)
        if eta < 0:
            raise ValueError("negative error")
        return self._cost(2 * eta, fixed)

    def width(self, budget, *, fixed=False):
        """Return A_j (fixed) or B_j (adaptive) as an exact rational or +inf.

        Find the first *closed* noise diameter at which the budget fails.
        Common slope intervals change only at pairwise difference magnitudes.
        Width zero can mean that even noiseless slopes do not suffice.
        """
        if type(budget) is not int or budget < 0:
            raise ValueError("budget must be a nonnegative integer")
        lo, hi = 0, len(self.breakpoints)
        while lo < hi:
            i = (lo + hi) // 2
            if self._cost(self.breakpoints[i], fixed) <= budget:
                lo = i + 1
            else:
                hi = i
        return inf if lo == len(self.breakpoints) else self.breakpoints[lo]
