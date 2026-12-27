"""Cross-check integer frame calculations and the exponents of K."""

import json
import unittest
from pathlib import Path

from check_frames import score
from check_powers import verify


class Gain(unittest.TestCase):
    def test_margins(self):
        self.assertEqual(verify()["margin"], 21)
        for options in (
            {"angular": -400},
            {"narrow": 308},
            {"narrow": 280},
            {"product": 235},
            {"wide": 33000},
            {"first": 120},
            {"m": 84000},
        ):
            with self.assertRaises(ValueError):
                verify(**options)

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
