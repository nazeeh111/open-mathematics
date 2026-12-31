import json
import random
import unittest
from fractions import Fraction as F
from math import erfc, inf, sqrt
from pathlib import Path

from benchmarks.finite import exhaustive, trial
from inverse_physics import Box, Experiment, Instrument, scalar_reports
from inverse_physics.cli import run
from inverse_physics.gaussian import GaussianAction, optimal
from inverse_physics.networks import chain, dirichlet, star_triangle


class TestCore(unittest.TestCase):
    def test_noise_boundary(self):
        lab = chain(error=F(1, 4))
        self.assertEqual(lab.adaptive().cost, inf)
        self.assertEqual(lab.fixed().cost, inf)
        self.assertIsNone(lab.cheapest_pair("edge3", "edge4"))
        self.assertTrue(lab.obstruction_witness())
        self.assertEqual(chain(error="0.249999999999").adaptive().cost, 3)
        a = Box.around([1, 2], [1, 0])
        self.assertTrue(a.contains([2, 2]))
        self.assertEqual(a.signed_gap(Box([2, 2], [3, 4])), 0)
        self.assertFalse(a.contains([2, 1]))

    def test_experiment_costs(self):
        law = star_triangle()
        self.assertEqual(law.adaptive().tests, ("Laplace-1",))
        self.assertEqual(law.cheapest_pair("triangle", "star")["gap"], "13/300")
        for k in "abc":
            self.assertIsNotNone(law.common_reading("DC-" + k))
        self.assertEqual(law.fixed().cost, F(3))
        self.assertIsNone(law.obstruction_witness())

    def test_weak_link(self):
        for n in range(2, 13):
            t = chain(n, weak=n + 1)
            self.assertEqual(t.fixed().cost, n - 1)
            self.assertEqual(t.adaptive().cost, (n - 1).bit_length())
        self.assertEqual(len(chain(25).obstructions()), 300)

    def test_triplet(self):
        # Every pair admits an answer, all three together have none.
        r = {"x": ["a", "b"], "y": ["a", "c"], "z": ["b", "c"]}
        t = Instrument(r, [])
        self.assertEqual(t.obstructions(), (7,))
        self.assertEqual(t.obstruction_witness()["worlds"], ("x", "y", "z"))
        self.assertEqual(t.adaptive().cost, inf)
        e = Experiment("cheap", "1/3", {k: Box.around(int(k == "y")) for k in r})
        t = Instrument(r, [e])
        self.assertEqual(t.fixed().cost, F(1, 3))
        self.assertEqual(t.adaptive().cost, F(1, 3))
        self.assertEqual(t.accepted(t.observe("cheap", 0)), ["b"])

    def test_witness_inside_larger_state(self):
        lab = Instrument(
            {"a": "a", "b": "b", "c": "c"},
            [Experiment("one", 1, {"a": Box(0, 1), "b": Box(1, 2), "c": Box(4, 5)})],
        )
        reply = run(lab.encode())["witness"]
        self.assertEqual(reply["worlds"], ("a", "b"))
        self.assertEqual(reply["common_replies"], {"one": ["1"]})

    def test_real_target(self):
        lab = Instrument(scalar_reports({"a": "1/7", "b": "3/7"}, F(1, 7)), [])
        self.assertEqual(lab.accepted(), ["2/7"])
        self.assertEqual(lab.adaptive().cost, 0)
        self.assertEqual(lab.fixed().cost, 0)

    def test_vector_prediction(self):
        names = {"a": "a", "b": "b", "c": "c"}
        e = Experiment(
            "joint",
            1,
            {"a": Box([0, 0], [2, 1]), "b": Box([0, 1], [2, 2]), "c": Box([2, 2], [2, 3])},
        )
        lab = Instrument(names, [e])
        self.assertEqual(set(lab.branches("joint")), {3, 6})
        self.assertEqual(lab.observe("joint", [2, 1]), 3)
        self.assertIsNone(lab.common_reading("joint"))
        with self.assertRaisesRegex(ValueError, "inconsistent"):
            lab.observe("joint", [0, 4])
        self.assertEqual(lab.names(), tuple(names))

    def test_malformed_inputs(self):
        for f in (
            lambda: Box.around(1, -1),
            lambda: Box(1, 0),
            lambda: Box([], []),
            lambda: Box.around(float("nan")),
            lambda: Box.around(True),
            lambda: chain(1),
            lambda: chain().names(0),
            lambda: Experiment("bad", 0, {"a": Box(1, 1)}),
            lambda: dirichlet([(0, 1, 1)], {}),
            lambda: scalar_reports({"x": 0}, -1),
            lambda: Instrument({}, []),
        ):
            with self.assertRaises(ValueError):
                f()

    def test_independent(self):
        rng = random.Random(77192)
        for _ in range(80):
            lab = trial(rng)
            self.assertEqual((lab.fixed().cost, lab.adaptive().cost), exhaustive(lab.encode()))

    def test_gaussian(self):
        a = GaussianAction("coarse", 2, [1, 1], [2, 1], [1, 3])
        b = GaussianAction("fine", 3, 0, 1.5, 1)
        stat = optimal([a, b], 5)
        self.assertEqual(stat["squared_distance"], "13/4")
        self.assertAlmostEqual(stat["minimax_error"], 0.5 * erfc(sqrt(13 / 32)))
        self.assertEqual(optimal([a, b], 0)["minimax_error"], 0.5)
        self.assertEqual(optimal([a, b], 4)["counts"], {"fine": 1})
        weak = GaussianAction("weak", 3, 0, 1.3, 1)
        self.assertEqual(optimal([a, weak], 4)["counts"], {"coarse": 2})
        for cost in (-1, 0.3):
            with self.assertRaises(ValueError):
                optimal([a], cost)

    def test_portable(self):
        root = Path(__file__).resolve().parents[1]
        for name in ("bridge", "thermal", "disks", "tank"):
            spec = json.loads((root / "examples" / (name + ".json")).read_text())
            self.assertEqual(Instrument.from_dict(spec).encode(), spec)
        out = run(json.loads((root / "examples" / "bridge.json").read_text()), [("tap4", "1/4")])
        self.assertEqual(out["next"], "tap6")
        self.assertEqual(len(out["compatible"]), 4)
        self.assertEqual(len(out["trace"][0]["prior"]), 8)
