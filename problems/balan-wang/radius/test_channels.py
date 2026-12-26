"""Regression tests for exact channel bounds and recovery."""

import json
import random
import unittest
from copy import deepcopy
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path

import channels
import check_channel
import check_decode
import decode
import midpoint

BASE = Path(__file__).resolve().parent


def line_grid(m, n):
    return [[(i - 2) ** k for k in range(m)] for i in range(n)]


def observation(x, b):
    return {"format": "bw-peak-observation-v1", "rows": x, "data": b}


class ChannelTests(unittest.TestCase):
    def compare(self, x):
        fast = channels.radius(x, digits=18)
        ref = channels.radius(x, digits=18, all_signs=True)
        self.assertEqual((fast["lo"], fast["hi"]), (ref["lo"], ref["hi"]))
        self.assertGreater(fast["lo"], 0)
        self.assertLessEqual(fast["hi"] - fast["lo"], 2)
        self.assertEqual(
            ref["tested_corners"], comb(len(x), len(x[0])) * 2 ** (len(x[0]) - 1)
        )
        return fast

    def test_positive(self):
        for m in range(2, 6):
            n = 2 * m + 1
            x = line_grid(m, n)
            q = self.compare(x)
            self.assertEqual(q["tested_corners"], n)
            minors = channels.ordered_minors(x, m)
            for B in combinations(range(n), m):
                signed = channels.sign_corner(B, minors, n)
                interval = any(
                    set(B) == {(j + i) % n for j in range(m)} for i in range(n)
                )
                self.assertEqual(signed is not None, interval)

    def test_random(self):
        rng = random.Random(5194021)
        for m in range(2, 6):
            for n in {m + 1, 2 * m - 1}:
                for _ in range(4):
                    x = [
                        [rng.randrange(-(10**6), 10**6) for _ in range(m)]
                        for _ in range(n)
                    ]
                    a = self.compare(x)
                    rng.shuffle(x)
                    y = [
                        [(-1) ** i * (i + 1) * k for k in row]
                        for i, row in enumerate(x)
                    ]
                    b = channels.radius(y, 18)
                    self.assertEqual((a["lo"], a["hi"]), (b["lo"], b["hi"]))

    def test_example(self):
        frame = channels.read(BASE / "unit-direction.json")
        result = self.compare(frame)
        self.assertEqual(result["tested_corners"], 11)
        self.assertEqual(result["lo"] // 1000, 94862714353180)

    def test_all_checker_paths(self):
        # The first two inverse columns have negative inner product at the
        # worst block despite the common maximizing sign. The absolute-sum
        # test alone loses sharpness and forces the full enumeration path.
        rows = [[-1600, 0, 0, 0, 51, s] for s in (50, -50)]
        rows += [[4, 9 * a, 9 * b, 9 * a * b, 0, 0] for a in (1, -1) for b in (1, -1)]
        rows.append([-14400, 0, 0, 0, 714, 0])
        cert = self.compare(rows)
        rec = {"rows": rows, "channel": cert}
        self.assertEqual(cert["signs"], [1] * 6)
        self.assertIn(
            "2 spectral, 4 absolute sums, 1 all signs", check_channel.verify(rec)
        )
        for k in ("lo", "hi"):
            bad = deepcopy(rec)
            for v in ("lo", "hi"):
                bad["channel"][v] += 2 if k == "lo" else -2
            with self.assertRaisesRegex(ValueError, "lower" if k == "lo" else "upper"):
                check_channel.verify(bad)

    def test_invalid(self):
        for x in (
            [],
            [[1, 2], [1, 2], [2, 1]],
            [[1, 2], [2, 1], [0, 0]],
            [[1, True], [0, 1], [1, 2]],
        ):
            with self.assertRaises(ValueError):
                channels.radius(x)

    def test_observations(self):
        for m in (2, 3):
            x = line_grid(m, 2 * m - 1)
            signal = list(range(1, m + 1))
            data = [abs(decode.dot(r, signal)) for r in x]
            for b in (
                data,
                [0] * len(x),
                [str(t + Q((-1) ** k, 10000)) for k, t in enumerate(data)],
            ):
                rec = decode.decode(observation(x, b))
                check_decode.verify(rec)
                y = list(map(Q, rec["estimate"]))
                err2 = min(
                    sum((v - u * s) ** 2 for u, v in zip(signal, y, strict=True))
                    for s in (-1, 1)
                )
                if b == data:
                    self.assertEqual(err2, 0)
                elif not any(b):
                    self.assertEqual(y, [0] * m)
                else:
                    self.assertGreater(
                        Q(rec["lower_squared"]) * sum(t * t for t in signal),
                        Q(4, 10**8),
                    )
                    self.assertLessEqual(Q(rec["lower_squared"]) * err2, Q(1, 10**8))

    def test_midpoint_data(self):
        original = json.loads((BASE / "midpoint.json").read_text())
        for target in (0, 2):
            record = deepcopy(original)
            values = record["observation"]["data"]
            values[target] = str(
                -Q(values[target]) if target == 0 else Q(values[target]) + 1
            )
            with self.assertRaisesRegex(ValueError, "original midpoint data"):
                midpoint.compare(record)

    def test_rejected(self):
        obs = observation(line_grid(2, 3), [1, 2, 1])
        rec = decode.decode(obs)
        check_decode.verify(rec)
        for field, value in (
            ("estimate", ["333", "777"]),
            ("lower_squared", "1"),
            ("retained", False),
            ("scale", 1),
        ):
            bad = deepcopy(rec)
            bad[field] = value
            with self.assertRaises(ValueError):
                check_decode.verify(bad)
        for bad in (
            observation(line_grid(5, 9), [0] * 9),
            observation(line_grid(2, 3), [True, 2, 3]),
        ):
            with self.assertRaises(ValueError):
                decode.decode(bad)


if __name__ == "__main__":
    unittest.main()
