from __future__ import annotations

import json
import math
import unittest
from fractions import Fraction as F
from pathlib import Path

from inverse_physics.band_solver import PowerSeries, profile
from inverse_physics.bands import (
    BALANCED,
    DELTA,
    FULL,
    GAMMA,
    NOISE,
    BandExperiment,
    constrain,
    fixed_drive,
    hull,
    unit_circle,
)

ROOT = Path(__file__).resolve().parents[1]


class TestBands(unittest.TestCase):
    def test_kernels(self):
        for j in range(1, 5):
            x = [0, 0, 0, 0]
            x[j - 1] = 1
            h = profile(x)
            self.assertEqual(len(h), 5)

            def moment(z, pattern=h):
                return sum(v / (z + (a + i) // 2 + 1) for (a, i), v in pattern.items())

            self.assertGreater(moment(0), 0)
            for k in range(1, 5):
                self.assertEqual(moment(k), 0)
        with self.assertRaises(ValueError):
            profile([0, 1, 1, 0])

    def test_phase_and_axis_cut(self):
        for j in range(-250, 256):
            t = F(j, 137)
            u, v = unit_circle(t)
            self.assertLess(abs(float(u) - math.cos(math.tau * float(t % 1))), 2e-15)
            self.assertLess(abs(float(v) - math.sin(math.tau * float(t % 1))), 2e-15)
        for t in (F(0), F(1, 4), F(1, 2), F(7, 10), F(999, 1000)):
            s = constrain(FULL, t, F(1), 1 + NOISE)
            self.assertTrue(any(a <= t <= b for a, b in s))
            l, r = hull(s)
            self.assertLess(r - l, F(1, 100))
            self.assertTrue(any(l <= t + i <= r for i in (0, 1)))

    def test_all_fixed_drives(self):
        phases = set()
        for j in range(1972):
            d = fixed_drive(j)
            x, y = d.phases
            self.assertNotIn((x, y), phases)
            self.assertNotIn(((x + F(1, 2)) % 1, (y + F(1, 2)) % 1), phases)
            phases.add((x, y))
            norm = sum(a * a for a in d.weights) / 2
            self.assertTrue(F(999999, 1000000) < norm <= 1)
        self.assertEqual(fixed_drive(1971).phases, (F(1, 4), F(3, 4)))
        self.assertLess(2 * BALANCED**2, 1)

    def test_series_and_reciprocity(self):
        for x in ((0, 1, 0, 0), (0, 0, 0, 1), (F(1, 2),) * 4):
            a, b = (PowerSeries.for_world(x, n) for n in (2, 3))
            self.assertLess(b.radius / GAMMA, F(11, 10**19))
            for i in (0, 13, 777, 1971):
                f = fixed_drive(i).weights
                lo, hi = a.enclosure(f)
                low, high = b.enclosure(f)
                self.assertTrue(lo < low < high < hi)
                q = b.contributions(f)
                self.assertEqual(q[0], GAMMA * sum(v * w for v, w in zip(f[1:], x, strict=True)))
                self.assertLess(q[1], 0)

    def test_both_last_outcomes(self):
        data = json.loads((ROOT / "benchmarks/bands.json").read_text())
        unit = F(data["unit"])
        for branch, label in enumerate(("low", "high")):
            t = BandExperiment()
            run = data["adaptive"]
            for j, ((_, _, y), description) in enumerate(
                zip(run["readings"], run["design"], strict=True)
            ):
                drive = t.next_drive()
                self.assertEqual(drive.weights, tuple(map(F, description["weights"])))
                if j >= 10:
                    self.assertEqual(sum(map(len, t.cells())), 36 - (j - 10))
                verdict = t.observe((y if y is not None else run["final_replies"][branch]) * unit)
                self.assertEqual(verdict, label if y is None else None)
            self.assertEqual(len(t.history), 45)
            self.assertIsNone(t.next_drive())
            with self.assertRaises(RuntimeError):
                t.observe(0)

    def test_angular_trials(self):
        for band in (0, 1):
            for j in range(19):
                x = unit_circle(F(j, 19))
                t = BandExperiment()
                while t.verdict is None:
                    f = t.next_drive().weights
                    val = sum(f[2 * band + 1 + i] * x[i] for i in range(2))
                    yi = (NOISE, -NOISE, F(0), -min(NOISE, max(-NOISE, val)))[
                        (j + len(t.history)) % 4
                    ]
                    t.observe((val + yi - DELTA) * GAMMA)
                self.assertEqual(t.verdict, ("low", "high")[band])
                self.assertLessEqual(len(t.history), 45)

    def test_inconsistent_reading(self):
        t = BandExperiment()
        self.assertEqual(t.observe(3 * GAMMA), "inconsistent")
        self.assertIsNone(t.next_drive())


if __name__ == "__main__":
    unittest.main()
