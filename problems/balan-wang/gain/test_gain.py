"""Cross-check integer frame calculations and the exponents of K."""

import json
import unittest
from pathlib import Path

from check_extrapolation import check
from check_frames import score
from check_powers import verify


class Gain(unittest.TestCase):
    def test_margins(self):
        self.assertEqual(verify()["margin"], 5)
        self.assertEqual(verify(m=30000)["margin"], 5)
        for options in (
            {"angular": -630},
            {"narrow": 291},
            {"narrow": 289},
            {"product": 689},
            {"truncation": -13000},
            {"wide": 14000},
            {"first": 640},
            {"m": 29800},
        ):
            with self.assertRaises(ValueError):
                verify(**options)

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
