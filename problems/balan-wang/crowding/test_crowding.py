"""End-to-end tests on real integer directions, singular inputs and corrupt reports."""

import json
import random
import unittest
from copy import deepcopy
from itertools import combinations
from pathlib import Path

import profile_frames as make
import verify_profile as check


class Profiles(unittest.TestCase):
    def test_small(self):
        rng = random.Random(281052629)
        for m in (3, 4, 5):
            for rows in (
                [[x**j for j in range(m)] for x in range(-m + 1, m)],
                [
                    [rng.randrange(-1000, 1001) for _ in range(m)]
                    for _ in range(2 * m - 1)
                ],
            ):
                a = make.analyze(rows)
                check.verify(a)
                b = make.analyze(
                    [[(-2) ** i * z for z in row] for i, row in enumerate(rows)]
                )
                self.assertEqual(a["omega"], b["omega"])
                self.assertEqual(a["angular"], b["angular"])
                rng.shuffle(rows)
                c = make.analyze(rows)
                self.assertEqual(a["omega"]["lo"], c["omega"]["lo"])
                self.assertEqual(a["angular"], c["angular"])

    def test_large_energy(self):
        for n in (10**8, 10**9, 10**10):
            rows = [[1, 0, 0], [0, 1, 0], [0, 0, 1], [1, n, 1], [1, 2, 3]]
            rec = make.analyze(rows)
            check.verify(rec)
            self.assertGreater(rec["angular"]["mean_energy"][0], 10**17)
            rec["angular"]["mean_energy"] = [
                z + 3 for z in rec["angular"]["mean_energy"]
            ]
            with self.assertRaisesRegex(ValueError, "enclosure"):
                check.verify(rec)

    def test_edges(self):
        # A shifted diagonal with a zero eigenvalue must fail the strict test.
        # e[1] and e[2] correspond to eigenvalues 4 and 9.
        self.assertTrue(make.above([1, 13, 36], 1))
        self.assertFalse(make.above([1, 13, 36], 2))
        self.assertFalse(make.above([1, 13, 36], 4))
        for x in [[], [[0, 0, 0]] * 5, [[1, 1, 1]] * 5, [[1, True, 1]] * 5]:
            with self.assertRaises(ValueError):
                make.analyze(x)

    def test_all_graphs(self):
        n = 5
        edges = list(combinations(range(n), 2))
        for bits in range(1 << len(edges)):
            selected = {pair for i, pair in enumerate(edges) if bits & (1 << i)}
            adj = {1 << i: 0 for i in range(n)}
            for i, j in selected:
                adj[1 << i] |= 1 << j
                adj[1 << j] |= 1 << i
            self.assertEqual(
                make.separated(adj, (1 << n) - 1), check.packing([selected] * n)
            )

    def test_mutations(self):
        rec = json.loads((Path(__file__).parent / "examples/m4.json").read_text())
        check.verify(rec)
        for step in (-1, 1):
            bad = deepcopy(rec)
            bad["omega"]["hi"] += step
            bad["omega"]["lo"] += step
            with self.assertRaisesRegex(ValueError, "endpoint"):
                check.verify(bad)
        for key in ("mean_packing_size", "mean_energy"):
            bad = deepcopy(rec)
            bad["angular"][key] = [z + 2 for z in bad["angular"][key]]
            with self.assertRaisesRegex(ValueError, "enclosure"):
                check.verify(bad)
        for key in ("projections", "unordered_pairs"):
            bad = deepcopy(rec)
            bad["angular"][key] += 1
            with self.assertRaisesRegex(ValueError, "count"):
                check.verify(bad)
        bad = deepcopy(rec)
        bad["angular"]["by_packing_size"]["6"]["count"] -= 1
        with self.assertRaisesRegex(ValueError, "packing count"):
            check.verify(bad)
        bad = deepcopy(rec)
        bad["rows"][1] = bad["rows"][2]
        with self.assertRaises(ValueError):
            check.verify(bad)


if __name__ == "__main__":
    unittest.main()
