"""Slope budget checks against a literal subset recursion and an analytic rod."""

import json
import unittest
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import cosh, inf, sinh, sqrt
from pathlib import Path
from random import Random

from inverse_physics.core import Instrument
from inverse_physics.excursion import Excursion
from inverse_physics.thermal import flux_box, rod_instrument, rod_slopes, slot

ROOT = Path(__file__).resolve().parents[1]


def direct(reports, baseline, slopes, budget):
    """Formula in paper/budget.tex, independent of the interval planner."""
    worlds = tuple(reports)
    groups = tuple(tuple(w for w in worlds if baseline[w] == b) for b in set(baseline.values()))

    def bad(s):
        return not set.intersection(*(set(reports[x]) for x in s))

    def width(e, s):
        v = [slopes[e][x] for x in s]
        return max(v) - min(v)

    def subsets(s):
        return [t for i in range(1, len(s) + 1) for t in combinations(s, i) if bad(t)]

    @lru_cache(None)
    def value(j, s):
        if not bad(s):
            return inf
        if not j:
            return 0
        return max(
            (min(max(width(e, t), value(j - 1, t)) for t in subsets(s)) for e in slopes), default=0
        )

    need = [t for g in groups for t in subsets(g)]
    fixed = 0
    if not need:
        return inf, inf
    for actions in product(slopes, repeat=budget):
        fixed = max(fixed, min(max((width(e, t) for e in actions), default=0) for t in need))
    return min(value(budget, g) for g in groups), fixed


def layered_flux(n, j, h, x):
    """Solve for a uniform bump by exact piecewise transfer matrices in floats."""
    a, b = map(float, slot(n, j))
    u = 1.0
    v = 0.0
    flux = None
    grid = sorted(set([0.0, a, b, 1.0, x]), reverse=True)
    for hi, lo in zip(grid, grid[1:]):
        if hi == x:
            flux = -v
        r = sqrt(h * (1 + 2 * n if a < (lo + hi) / 2 < b else 1))
        c, s = cosh(r * (hi - lo)), sinh(r * (hi - lo))
        u, v = c * u - s * v / r, c * v - r * s * u
    return (-v if x == 0 else flux) / u


class WidthTest(unittest.TestCase):
    def test_literal_recursion(self):
        rng = Random(92871)
        for _ in range(18):
            reports = {str(i): rng.sample("abc", rng.randrange(1, 4)) for i in range(5)}
            f = {w: rng.randrange(2) for w in reports}
            slopes = {e: {w: F(rng.randrange(-2, 4), 3) for w in reports} for e in "uvw"}
            model = Excursion(reports, f, slopes)
            for j in range(4):
                self.assertEqual(
                    (model.width(j), model.width(j, fixed=True)), direct(reports, f, slopes, j)
                )

    def test_first_reply_selects_action(self):
        reports = {w: w for w in "abcd"}
        f = dict(a=0, b=0, c=1, d=1)
        model = Excursion(
            reports, f, {"u": dict(a=0, b=1, c=0, d=0), "v": dict(a=0, b=0, c=0, d=2)}
        )
        self.assertEqual(model.width(1), 1)
        self.assertEqual(model.width(1, fixed=True), 0)
        self.assertEqual(model.width(2, fixed=True), 1)
        self.assertEqual(model.count("1/2"), inf)
        lab, state = model.policy("1/4", 1)
        self.assertEqual(lab.adaptive(state).tests, ("v",))
        self.assertEqual(lab.names(lab.observe("v", (1, "7/4"), state)), ("d",))
        with self.assertRaises(ValueError):
            model.policy(0, 3)

    def test_obstruction_requires_three(self):
        model = Excursion(dict(a="none", b="none"), dict(a=0, b=1), {})
        self.assertEqual(model.width(0), inf)
        t = Excursion(
            dict(a=["u", "w"], b=["v", "w"], c=["u", "v"]),
            dict(a=0, b=0, c=0),
            {"a": dict(a=0, b=1, c=2)},
        )
        self.assertEqual(t.width(1), 2)
        self.assertEqual(t.count("3/4"), 1)
        self.assertEqual(t.count(1), inf)
        with self.assertRaises(ValueError):
            t.width(-1)
        with self.assertRaises(ValueError):
            t.instrument(-1)
        with self.assertRaises(ValueError):
            Excursion({"x": "x"}, {}, {"bad": {"x": 1}})

    def test_width_orders(self):
        for n in range(2, 9):
            m = rod_slopes(n)
            for j in range(n):
                b = 1 if n <= 2**j else F(1, 2) if n < 2 ** (j + 1) else 0
                a = 1 if n <= j + 1 else F(1, 2) if n <= 2 * j + 1 else 0
                self.assertEqual(m.width(j), b)
                self.assertEqual(m.width(j, fixed=True), a)

    def test_positive_step(self):
        example = json.loads((ROOT / "examples/rod.json").read_text())
        lab = Instrument.from_dict(example)
        self.assertEqual(lab.encode(), rod_instrument(median_known=True).encode())
        self.assertEqual(lab.adaptive().cost, 2)
        self.assertEqual(lab.fixed().cost, 3)
        for j in range(1, 8):
            state = lab.full
            while not lab.accepted(state):
                name = lab.adaptive(state).tests[0]
                x = (int(name[3:]) - 0.5) / 7
                raw = layered_flux(7, j, 1 / 128, x)
                state = lab.observe(name, raw - 1 / 1024, state)
                self.assertIn(str(j), lab.names(state))
            self.assertEqual(lab.accepted(state), [str(j)])
        self.assertEqual(rod_instrument(ratio="1/2").adaptive().cost, inf)

    def test_continuous_flux(self):
        for n in (5, 13):
            for s in (1 / 256, 0.05, 1.0, 25.0):
                for i in range(37):
                    x = i / 36
                    series = []
                    for j in range(1, n + 1):
                        z = layered_flux(n, j, s, x)
                        b = flux_box(n, j, x, s, median_known=True)
                        self.assertLessEqual(float(b.lo[0]) - 1e-12, z)
                        self.assertLessEqual(z, float(b.hi[0]) + 1e-12)
                        series.append(z)
                    self.assertLessEqual(max(series) - min(series), s + 1e-12)
        self.assertEqual(flux_box(5, 1, 0, 0).lo, (0,))
        with self.assertRaises(ValueError):
            flux_box(7, 0, 0.0, 0.5)
        with self.assertRaises(ValueError):
            flux_box(7, 1, 1.1, 0.5)


if __name__ == "__main__":
    unittest.main()
