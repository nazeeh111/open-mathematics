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
        from check_powers import COVER, Powers as P, check_cover
        self.assertEqual(check_cover(), [F(1, 18), F(10, 31), F(3, 25), F(1, 6),
                                         F(97, 130), F(14, 23), F(127, 775)])
        for l, h, orders in COVER:
            for x in (l, (l+h)/2, h):
                r = verify(x, orders)
                self.assertEqual(r["threshold"].main, 0)
                self.assertLess(r["threshold"].slack, 0)
                self.assertEqual([v for k, v in r.items() if k.startswith('repeated')],
                                 [P(0, -1)]*len(orders))
                self.assertTrue(all(v.main < 0 for k, v in r.items() if k.startswith('density')))
                self.assertEqual(r["large coefficients"], P(0, -2/x if x else -1))

    def test_logarithmic_loss(self):
        from fractions import Fraction as F
        with self.assertRaisesRegex(ValueError, "threshold"):
            verify(1, (22, 14, 4, 2), slack=1)
        with self.assertRaisesRegex(ValueError, "density"):
            verify(F(1, 2), (14, 8, 2), gap=F(7, 34))

    def test_rejected_powers(self):
        from check_powers import Powers as P, COVER, check_cover
        for x, orders in ((1, (4, 2)), (1, (20, 18, 2)), (1, (20, 18, 15, 2)),
                          (0, (14, 8, 8, 2)), (0, (14, 2, 8)), (0, []),
                          (True, (10,)), (3, (4, 2)), (-1, (4, 2))):
            with self.subTest(x=x, orders=orders), self.assertRaises(ValueError):
                verify(x, orders)
        for rows in (COVER[:-1], COVER[1:], COVER[:4]+COVER[3:]):
            with self.assertRaises(ValueError):
                check_cover(rows)
        for bad in (True, 0.1, "4"):
            with self.assertRaises(ValueError):
                P(bad)
            with self.assertRaises(ValueError):
                P(1)**bad

    def test_power_constraints(self):
        from fractions import Fraction as F
        from check_powers import SPECIAL, optimum, exponent
        for x, orders, n, d in SPECIAL:
            self.assertEqual(optimum(x)[0], n)
            self.assertEqual(exponent(x), d)
            verify(x, orders)
        for x in map(F, ("0", "1/8", "1/3", "2/5", "1/2", "2/3", "7/8", "1")):
            self.assertLess(optimum(x)[0], exponent(x))

    def test_sources(self):
        from check_tables import article, check as check_tables
        text = article().read_text(encoding='utf-8')
        self.assertEqual(check_tables(text), (7, 3))
        for before, after in [('127/775', '127/774'), ('39.29', '40.31'),
                              ('/14/27.21', '/14/28.29'), ('1.12138/', '1.22138/'),
                              ('0.376692', '0.376699'), ('0.268351', '0.268352'), ('8.8\\%', '9.1\\%')]:
            with self.subTest(target=before), self.assertRaises(ValueError):
                check_tables(text.replace(before, after))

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
