"""Use the certified 64-wall instrument without any numerical dependencies."""

import json
import unittest
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory

from benchmarks.receiver_replay import audit
from inverse_physics.receivers import ReceiverPlan, WallSearch

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "proofs/receiver-plan.json"


class TestReceivers(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plan = ReceiverPlan.read(TABLE)

    def test_certified_branches(self):
        p = self.plan
        self.assertEqual(p.interval, (F(1, 2400000), F(1, 1500000)))
        for noise in p.interval:
            for label in range(1, 65):
                s = WallSearch(p, noise)
                for depth in range(6):
                    t = s.propose()
                    y = p.witness(t.split, label)
                    self.assertEqual(s.observe(t.split, y), label if depth == 5 else None)
                    self.assertEqual(len(s.survivors), 32 >> depth)
                    self.assertIn(label, s.survivors)
                self.assertIsNone(s.propose())
                self.assertEqual(s.identified, label)
                self.assertEqual(len(s.history), 6)

    def test_full_fixed_order(self):
        p = self.plan
        for label in (63, 64):
            s = WallSearch(p)
            for j in range(1, p.count):
                s.observe(j, p.witness(j, label))
                self.assertEqual(len(s.survivors), 64 - j)
            self.assertEqual(s.identified, label)

    def test_each_missing_threshold(self):
        p = self.plan
        for j in range(1, p.count):
            self.assertEqual(j, p.separator(j, j + 1).split)
            for t in p.tests:
                self.assertEqual(p.witness(t.split, j) == p.witness(t.split, j + 1), t.split != j)
        costs = [100] * 63
        costs[50] = 1
        self.assertEqual(p.separator(54, 21, costs).split, 51)
        self.assertEqual(p.separator(22, 29, costs).split, 22)
        self.assertIsNone(p.separator(21, 21))

    def test_false_data_and_boundary_noise(self):
        p = self.plan
        s = WallSearch(p)
        with self.assertRaises(ValueError):
            s.observe(1, (999, 0))
        self.assertEqual(s.history, [])
        x, y = p.predict(32, 12)
        r = s.noise + p.error
        s.observe(32, (x + 3 * r / 5, y + 4 * r / 5))
        self.assertIn(12, s.survivors)
        self.assertLessEqual(max(s.survivors), 32)
        saved = (s.survivors, list(s.history))
        with self.assertRaises(ValueError):
            s.observe(32, p.witness(32, 56))
        self.assertEqual(saved, (s.survivors, s.history))
        for j in (0, -1, 64, True):
            with self.assertRaises(ValueError):
                p.predict(j, 1)
        for noise in (p.interval[0] - p.tick, p.interval[1] + p.tick):
            with self.assertRaises(ValueError):
                WallSearch(p, noise)
        with self.assertRaises(ValueError):
            p.separator(1, 2, [1])
        with self.assertRaises(ValueError):
            p.separator(1, 2, [-1] * 63)

    def test_reject_bad_margin_and_bad_witness(self):
        with TemporaryDirectory() as tmp:
            path = Path(tmp) / "plan.json"
            for field in ("twice_threshold", "common", "slot"):
                doc = json.loads(TABLE.read_text())
                t = doc["tests"][10]
                if field == "common":
                    t[field][0][0] += doc["unit"]
                elif field == "slot":
                    t[field] = doc["tests"][9][field]
                else:
                    t[field] += 10**20
                path.write_text(json.dumps(doc))
                with self.assertRaises(ValueError):
                    ReceiverPlan.read(path)

    def test_independent_solver_raw_values(self):
        measurements = json.loads((ROOT / "benchmarks/receiver_readings.json").read_text())
        outcome = audit(self.plan, measurements)
        self.assertEqual(outcome["identified"], 1024)
        self.assertEqual(outcome["longest"], 6)
        self.assertLess(outcome["max_scaled_prediction_difference"], 1e-5)
        measurements["readings"][0][0][0] += 0.01
        with self.assertRaises(ArithmeticError):
            audit(self.plan, measurements)


if __name__ == "__main__":
    unittest.main()
