"""Deletion and two-level volume ratios for real example rows and boundary cases."""

import json
import random
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from pathlib import Path

import distances
import verify_distances as other


class Distances(unittest.TestCase):
    def test_settings_and_scalings(self):
        rng = random.Random(734)
        for m in (3, 4, 5):
            x = [[rng.randrange(-50, 51) for _ in range(m)] for _ in range(2 * m - 1)]
            for score in (Q(3, 4), Q(10, 7)):
                a = distances.analyze(x, score, 9)
                other.verify(a)
                y = [[(-2) ** i * z for z in row] for i, row in enumerate(x)]
                rng.shuffle(y)
                b = distances.analyze(y, score, 9)
                other.verify(b)
                self.assertEqual(a["levels"], b["levels"])
                self.assertEqual(a["ratios"], b["ratios"])
        for threshold in (Q(-3, 5), 0, 0.75, False):
            with self.assertRaises(ValueError):
                distances.analyze(x, threshold)
        with self.assertRaises(ValueError):
            distances.analyze([[1, 0, 0]] * 5)

    def test_near_parallel(self):
        n = 10**22
        rows = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [n, 1, 1], [1, 2, 3]]
        a = distances.analyze(rows, 1, 15)
        other.verify(a)
        restored = a["levels"]["1"]["restored_triples"]
        self.assertGreaterEqual(restored, 2)
        self.assertGreater(a["levels"]["1"]["restored_probability"][0], 0)

    def test_equalities(self):
        # r_{K,2} equals one in the two-row block K = {2,4}.
        rows = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, 1, 1], [1, 2, 3]]
        p = other.principal(rows)
        self.assertEqual(3 * p[(2, 4)], p[(4,)])
        lower = distances.analyze(rows, 1)
        higher = distances.analyze(rows, 1 + Q(1, 10**6))
        other.verify(lower)
        other.verify(higher)

        def strengths(a):
            return sum(i * k for i, k in enumerate(a["levels"]["1"]["count_histogram"]))

        self.assertGreater(strengths(lower), strengths(higher))

    def test_restoration_boundaries(self):
        # Check equality separately in the two inclusive distance tests.
        base = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
        for pair, a, expected in (
            ([[1, 1, 1], [7, -2, 1]], Q(1), [1, 2, 2]),
            ([[1, 1, 4], [10, 4, 1]], Q(6, 5), [3, 3, 1]),
        ):
            observed = []
            for side in (-1, 0, 1):
                record = distances.analyze(base + pair, a + Q(side, 10**6))
                other.verify(record)
                observed.append(record["levels"]["1"]["restored_triples"])
            self.assertEqual(observed, expected)

    def test_corruption(self):
        x = json.loads((Path(__file__).parent / "examples/m4.json").read_text())["rows"]
        record = distances.analyze(x)
        other.verify(record)
        for field in ("sets", "restored_triples"):
            item = deepcopy(record)
            item["levels"]["1"][field] += 1
            with self.assertRaises(ValueError):
                other.verify(item)
        for mut in (
            lambda a: a["ratios"]["1"],
            lambda a: a["levels"]["1"]["restored_probability"],
            lambda a: a["levels"]["1"]["mass_histogram"][0],
        ):
            item = deepcopy(record)
            interval = mut(item)
            interval[:] = [i + 4 for i in interval]
            with self.assertRaises(ValueError):
                other.verify(item)
        item = deepcopy(record)
        item["levels"]["2"]["count_histogram"][0] = False
        with self.assertRaises(ValueError):
            other.verify(item)
        item = deepcopy(record)
        item["rows"][1] = item["rows"][0]
        with self.assertRaises(ValueError):
            other.verify(item)


if __name__ == "__main__":
    unittest.main()
