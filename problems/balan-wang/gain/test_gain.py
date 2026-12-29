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
        from check_powers import Powers as P
        for nu, narrow, densities in (
            (1, -F(8, 5), [P(0, -F(487, 18)), P(-F(116, 63), -F(3391, 126)),
                           P(-F(19, 18), -F(415, 18)), P(-F(5, 9), -F(271, 18))]),
            (2, -F(83, 28), [P(-F(10, 17), -F(1227, 68)), P(-F(43, 34), -F(192, 17)),
                             P(0, -F(56, 17))]),
        ):
            r = verify(nu)
            self.assertEqual(r['threshold'], P(0, narrow))
            self.assertEqual([v for k, v in r.items() if k.startswith('density')], densities)
            self.assertEqual([v for k, v in r.items() if k.startswith('repeated')],
                             [P(0, -1)]*len(densities))
            self.assertEqual(r['large coefficients'], P(0, -2*nu))

    def test_logarithmic_loss(self):
        # A tied leading power is insufficient with a positive slack exponent.
        with self.assertRaisesRegex(ValueError, r'density 2: exponent \(0, 97/17\)'):
            verify(2, slack=10)
        with self.assertRaisesRegex(ValueError, 'threshold'):
            verify(1, slack=1)

    def test_rejected_powers(self):
        from check_powers import Powers as P
        for nu, opts in (
            (1, {'exponent': 71}), (2, {'exponent': 28}),
            (1, {'orders': (20, 18, 2)}), (2, {'orders': (14, 2)}),
            (1, {'orders': (18, 14, 2)}), (1, {'orders': (20, 18, 15, 2)}),
            (2, {'orders': (14, 8, 8, 2)}), (2, {'orders': (14, 2, 8)}),
            (2, {'orders': []}), (True, {}), (3, {}),
        ):
            with self.subTest(nu=nu, opts=opts), self.assertRaises(ValueError):
                verify(nu, **opts)
        for bad in (True, 0.1, "4"):
            with self.assertRaises(ValueError):
                P(bad)
            with self.assertRaises(ValueError):
                P(1)**bad

    def test_power_constraints(self):
        from fractions import Fraction as F
        from check_powers import lower_limit, necessary
        self.assertIsNone(necessary(1, 4))
        for nu, answer in ((1, (F(640, 9), 20)), (2, (F(481, 17), 14))):
            self.assertEqual(lower_limit(nu), answer)
            self.assertEqual(necessary(nu, answer[1]), answer[0])
            self.assertTrue(all(necessary(nu, k) >= answer[0] for k in range(6, 46, 2)))

    def test_sources(self):
        from check_tables import article, check as check_tables
        text = article().read_text(encoding='utf-8')
        self.assertEqual(check_tables(text), (6, 7))
        for before, after in [('(0,-56/17)', '(0,56/17)'), ('40.29', '40.31'),
                              ('/14/27.71', '/14/28.29'), ('$545/34$', '$546/34$')]:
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
