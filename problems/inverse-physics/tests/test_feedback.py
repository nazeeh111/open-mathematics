import json
import math
import random
import unittest
from pathlib import Path

from inverse_physics.feedback import SplitExperiment, angular, opening, pilots, setup

ROOT = Path(__file__).resolve().parents[1]
PARAMS = (1.0e-7, 0.5, 0.001)


def start(test):
    # A transcript satisfying all six opening tests. The unit-current
    # powers for dipoles and mixed drives are raw, not normalized.
    x = test.design["X"]
    for coeff in (4, 4, 0, 0, 4, 2, 2, 2, 2):
        assert test.observe(x * coeff) is None


class Feedback(unittest.TestCase):
    def test_budget(self):
        design = setup(*PARAMS)
        bounds = json.loads((ROOT / "proofs/feedback.json").read_text())["bounds"]
        for plan in ("adaptive", "fixed"):
            self.assertEqual([design[plan + "_" + k] for k in ("lower", "upper")], bounds[plan])
        self.assertEqual((design["refinements"], design["scan"]), (4, 12))
        self.assertAlmostEqual(
            design["epsilon"] / design["U"] + 60 * design["w"], design["normalized_radius"]
        )
        self.assertAlmostEqual(design["U"] / design["X"], design["w"])
        for args in (
            (0, 0.5, 0.1),
            (1e-7, 0, 0.01),
            (1e-7, 1, 0.01),
            (1e-7, 0.5, 1e-7),
            (1e-3, 0.5, 0.02),
            (1e-7, 0.5, 0.051),
            (math.inf, 0.2, 0.01),
        ):
            with self.assertRaises(ValueError):
                setup(*args)

    def test_reject_unresolved_power(self):
        for a in (1e-18, 1.6e-108, 1e-120):
            with self.assertRaisesRegex(ArithmeticError, "power scale"):
                SplitExperiment(a, 0.5, 0.001)
        x = 0.5 * (1e-18) ** 2
        u = math.sqrt(3 * math.sqrt(3)) * 1e-18 * x
        with self.assertRaises(ArithmeticError):
            opening(
                [
                    4 * x + 2 * u,
                    4 * x - 2 * u,
                    0,
                    0,
                    4 * x,
                    2 * x + u,
                    2 * x - u,
                    2 * x + u,
                    2 * x - u,
                ],
                x,
                u,
            )
        with self.assertRaises(ArithmeticError):
            opening([0] * 9, float("inf"), 1)
        # In the finite example the unit separation is visible in raw floats.
        d = setup(*PARAMS)
        base, unit = 3 * d["X"], d["U"]
        self.assertAlmostEqual((base + unit - base) / unit, 1, places=8)

    def test_drives(self):
        self.assertEqual(len(pilots()), 9)
        for d in (*pilots(), *(angular(j * math.pi / 11) for j in range(-22, 23))):
            self.assertAlmostEqual(sum(x * x + y * y for x, y in d.coefficients), 1)
            if d.phase is not None:
                self.assertAlmostEqual(sum(v * v for v in d.coefficients[0]), 0.75)
                self.assertAlmostEqual(sum(v * v for v in d.coefficients[2]), 0.25)
        with self.assertRaises(ValueError):
            angular(math.nan)

    def test_each_ordered_comparison(self):
        x, u = 10000, 1

        def raw(a=40000, b=40000, c=0, d=0, j=0, k=0, l=0):
            return [
                a,
                b,
                c,
                d,
                (a + b) / 2 + j,
                (a + c) / 2 + k,
                (b + c) / 2,
                (a + d) / 2 + l,
                (b + d) / 2,
            ]

        for kwargs, expected in [
            ({"j": 2, "k": 2}, ("pair", 1)),
            ({"a": 40008, "b": 40008}, ("single", 2)),
            ({"k": 2}, ("single", 3)),
            ({"c": 251, "l": 2}, ("single", 4)),
            ({"l": 2, "c": 10}, ("pair", 5)),
            ({"c": 6}, ("single", 6)),
            ({"j": 1.5, "k": 1.5, "l": 1.5, "c": 4}, (None, 0)),
        ]:
            self.assertEqual(opening(raw(**kwargs), x, u), expected)
        with self.assertRaises(ValueError):
            opening(raw()[:8], x, u)
        with self.assertRaises(ValueError):
            opening(raw(c=math.inf), x, u)

    def test_stop(self):
        test = SplitExperiment(*PARAMS)
        with self.assertRaises(ValueError):
            test.observe(math.nan)
        self.assertFalse(test.history)
        start(test)
        for _ in range(2):
            test.observe(3 * test.design["X"])
        self.assertEqual(test.verdict, "single")
        self.assertIsNone(test.next_drive())
        with self.assertRaises(RuntimeError):
            test.observe(0)

    def test_archived_nonlinear_replays(self):
        data = json.loads((ROOT / "benchmarks/feedback.json").read_text())
        for k, run in data["traces"].items():
            test = SplitExperiment(*PARAMS, adaptive=run["adaptive"])
            for step in run["steps"]:
                d = test.next_drive()
                self.assertEqual(d.label, step["drive"])
                for xy, uv in zip(d.coefficients, step["coefficients"], strict=True):
                    self.assertAlmostEqual(math.dist(xy, uv), 0, places=12)
                self.assertLessEqual(
                    abs(step["computed_power"] - step["raw_reply"]), test.design["epsilon"]
                )
                self.assertEqual(test.observe(step["raw_reply"]), step["verdict"])
                self.assertEqual(test.switch, step["switched"])
                if test.arc:
                    self.assertAlmostEqual(math.dist(test.arc, step["arc_after"]), 0, places=12)
            self.assertEqual(test.verdict, run["case"]["class"])
            self.assertTrue(test.switch == k.endswith("feedback"))
            self.assertEqual(len(test.history), 26 if test.adaptive else 60)
            self.assertLessEqual(len(test.history), test.budget)

    def test_angular_reduction(self):
        rng = random.Random(1729)
        for adaptive in (False, True):
            for j in range(168):
                test = SplitExperiment(*PARAMS, adaptive=adaptive)
                start(test)
                phi = math.tau * j / 168
                radius = (1.0, 1.001, 1.2, 2.8)[j % 4]
                cls = "single" if j % 3 == 0 else "pair"
                while test.verdict is None:
                    alpha = test.next_drive().phase
                    exact = (
                        radius * math.cos(phi - alpha) if cls == "pair" else math.sin(phi) * 0.52
                    )
                    e = test.design["normalized_radius"] * (1 - 1e-6)
                    offset = (
                        -math.copysign(e, exact),
                        e,
                        -e,
                        rng.uniform(-e, e),
                        (-1) ** len(test.history) * e,
                    )[j % 5]
                    raw = 3 * test.design["X"] + test.design["U"] * (exact + offset)
                    test.observe(raw)
                    if cls == "pair" and test.arc is not None:
                        lo, hi = test.arc
                        self.assertLessEqual(
                            abs(math.remainder(phi - (lo + hi) / 2, math.tau)), (hi - lo) / 2 + 1e-7
                        )
                self.assertEqual(test.verdict, cls)
                self.assertLessEqual(len(test.history), test.budget)


if __name__ == "__main__":
    unittest.main()
