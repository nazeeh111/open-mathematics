"""Small regression tests for the rank, parity and line calculations."""

import json
import unittest
from copy import deepcopy
from itertools import combinations
from pathlib import Path

import defects as make
import verify_defects as check

ROOT = Path(__file__).resolve().parent


class LineTests(unittest.TestCase):
    def test_lines(self):
        for p, r in [(3, 2), (3, 4), (5, 2), (5, 3)]:
            rec = make.record(p, r)
            old = json.loads((ROOT / "examples" / f"q{p**r}.json").read_text())
            self.assertTrue(check.exact(old, rec))
            check.verify(old, table=True)

    def test_table_completion(self):
        rec = make.record(3, 4)
        rec["block"] = sorted(set(rec["block"]) - {1} | {22})
        self.assertIn("on half [4, 5]", check.verify(rec))
        with self.assertRaisesRegex(ValueError, "noncanonical"):
            check.verify(rec, table=True)

    def test_bad_inputs(self):
        rec = make.record(5, 3)
        for field, value in [
            ("p", 15),
            ("r", 4),
            ("modulus", [0, 1, 0, 1]),
            ("trace", [3, 0, 0]),
            ("defects", [6, 7]),
            ("counts", []),
            ("cosets", 1),
            ("block", [1] * 63),
            ("base", []),
        ]:
            trial = deepcopy(rec)
            trial[field] = value
            with self.assertRaises((ArithmeticError, ValueError), msg=field):
                check.verify(trial)
        with self.assertRaises(ValueError):
            make.record(3, 3)

    def test_cube_parity(self):
        """The paired shifts in the third moment cancel only in odd degree."""
        for p, r in [(3, 4), (5, 3), (5, 4), (3, 6)]:
            f = make.first_modulus(p, r)
            chi = check.Field(p, f).chi
            q = p**r
            g = [sum(chi[i : i + p]) for i in range(0, q, p)]
            self.assertEqual(sum(g), 0)
            self.assertEqual(sum(x * x for x in g), q - p)
            if q == 81:
                self.assertEqual(sum(x**3 for x in g), -42)
                self.assertGreater(
                    (p * 42) ** 2, 4 * p * p * (p - 1) ** 2 * (p - 2) ** 2 * q
                )
            paired = -sum(chi[x] for x in range(1, p)) * 3 * p
            distinct = p * sum(x**3 for x in g) - paired
            self.assertLessEqual(
                distinct**2, 4 * p * p * (p - 1) ** 2 * (p - 2) ** 2 * q
            )
            self.assertLessEqual(p * sum(x**4 for x in g), 6 * p * p * q)
            z = p * sum(x**3 - x for x in g[1:])
            self.assertLessEqual(abs(z), 2 * (p - 1) * q)

    def test_every_plane_of_order_three(self):
        """Test all 126 ways to select five frequencies."""
        for S in combinations(range(9), 5):
            max_loss = 0
            energy = 0
            for a, b in [(1, 0), (0, 1), (1, 1), (1, 2)]:
                counts = [
                    sum((a * (x % 3) + b * (x // 3)) % 3 == i for x in S)
                    for i in range(3)
                ]
                energy += sum((2 * k - 3) ** 2 for k in counts)
                max_loss = max(max_loss, counts.count(0), counts.count(3))
            self.assertEqual(energy, 28)
            self.assertGreaterEqual(max_loss, 1)


if __name__ == "__main__":
    unittest.main()
