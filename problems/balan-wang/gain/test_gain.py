"""Cross-check integer frame calculations and the exponents of K."""

import json
import unittest
from pathlib import Path

from check_extrapolation import check
from check_frames import score
from check_powers import verify


class Gain(unittest.TestCase):
    def test_margins(self):
        from fractions import Fraction as F
        from check_powers import Powers, profile
        for nu, wanted in (
            (1, [14, -13, -70, 9, 14, 4, 14, 84]),
            (2, [9, -8, -38, F(15, 4), 8, F(17, 4), 9, 47]),
        ):
            self.assertEqual([p.main for p in vars(profile(nu)).values()], wanted)
        for nu, row in (
            (1, [-1, -1, -2, -1, -1, -F(16, 7), -1, -F(55, 2)]),
            (2, [-1, -1, -4, -1, -1, -F(7, 2), -1, -F(31, 3)]),
        ):
            self.assertEqual(list(verify(nu).values()), [Powers(0, x) for x in row])

    def test_rejected_powers(self):
        from check_powers import Powers as P
        for nu, opts in (
            (1, {"first": P(14, 10)}), (1, {"singular": P(-70, -40)}),
            (1, {"coefficient": P(9, 5)}), (1, {"first": P(14, 12)}),
            (1, {"narrow": P(4, 5)}), (1, {"product": P(14)}),
            (1, {"wide": P(85)}), (1, {"narrow": P(4, 1)}),
            (2, {"angle": P(-9)}), (2, {"coefficient": P(4)}),
            (2, {"singular": P(-37)}), (2, {"product": P(9)}),
            (2, {"wide": P(70)}), (2, {"narrow": P(3)}),
            (2, {"narrow": 4.25}), (2, {"unknown": P(4)}), (True, {}), (3, {}),
        ):
            with self.subTest(nu=nu, opts=opts), self.assertRaises(ValueError):
                verify(nu, **opts)
        for bad in (True, 0.1, "4"):
            with self.assertRaises(ValueError):
                P(bad)
            with self.assertRaises(ValueError):
                P(1)**bad

    def test_power_constraints(self):
        from check_powers import lower_limit, necessary
        self.assertIsNone(necessary(1, 4))
        for nu, answer in ((1, (210, 14)), (2, (109, 8))):
            self.assertEqual(lower_limit(nu), answer)
            self.assertEqual(necessary(nu, answer[1]), answer[0])
            self.assertTrue(all(necessary(nu, k) >= answer[0] for k in range(6, 102, 2)))

    def test_rational_target(self):
        r = check([[2, 0], [-3, 3], [4, -8], [-5, 15]])
        self.assertEqual(r["extrapolation"], [44, 3])
        self.assertEqual(r["witness"], [0, 1])
        self.assertEqual(r["admissible"], 4)

    def test_row_signs_and_right_maps(self):
        rows = [[1, 0], [0, 1], [1, 1], [2, 1], [3, 2]]
        rec = check(rows)
        self.assertEqual(rec["corners"], 20)
        self.assertEqual(rec["triples"], 30)
        self.assertEqual(rec, check([[x + 2 * y, 3 * x - y] for x, y in rows]))
        self.assertEqual(rec, check([[-x, -y] if x == 1 else [x, y] for x, y in rows]))
        with self.assertRaises(ValueError):
            check(rows[:-1] + [[0, 2]])
        with self.assertRaises(ValueError):
            check([[False, 1]] + rows[1:])

    def test_coordinates(self):
        src = Path(__file__).resolve().parents[1] / "certificates/frames/m4.json"
        rows = json.loads(src.read_bytes())["rows"]
        rec = score(rows)
        self.assertEqual(rec["blocks"], 35)
        self.assertEqual(rec["triples"], 630)
        self.assertGreater(rec["kappa"][0], rec["den"])
        other = score(
            [[(-2) ** i * x for x in row] for i, row in enumerate(reversed(rows))]
        )
        for key in ("kappa", "parseval_score", "blocks", "triples"):
            self.assertEqual(rec[key], other[key])

    def test_small(self):
        rows = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1], [1, 2, 3]]
        rec = score(rows)
        self.assertEqual(rec["triples"], 60)
        for data, target in ((rec, 27), (score([[2 * x, y, z] for x, y, z in rows]), 54)):
            lo, hi = data["kappa"]
            self.assertLess(lo * lo, target * data["den"] ** 2)
            self.assertGreater(hi * hi, target * data["den"] ** 2)
        with self.assertRaises(ValueError):
            score(rows, True)
        with self.assertRaises(ValueError):
            score(rows[:-1] + [rows[0]])
