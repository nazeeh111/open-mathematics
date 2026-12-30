"""Adversarial and exact arithmetic checks of both decoders."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json
import subprocess
import sys
import unittest

from check_equalize import assess, read
from sum_decode import (Decoder, amplitudes, certificate, distance2, example, gain_squared,
                        integer_design, margin, signal_norm2, solve)

HERE = Path(__file__).resolve().parent
M = [[1, i, i*i, i**3] for i in [-3, -2, 0, 1, 4, 5, 9]]


def independent_loss(A, y, k):
    # Enumerate retained sets independently, and fit signed data directly
    # on each possible active block, including both orientations.
    n, m = len(A), len(A[0])
    best = None
    for ids in combinations(range(n), n-k):
        for B in combinations(ids, m):
            for s in product((-1, 1), repeat=m):
                v = solve(A, B, [sign*max(0, y[i]) for i, sign in zip(B, s, strict=True)])
                u = amplitudes(A, v)
                err = sum(abs(u[i]-y[i]) for i in ids)
                if best is None or err < best:
                    best = err
    return best


class Decode(unittest.TestCase):
    def test_adversarial_midpoint(self):
        src = read(HERE/'weights/free-4.json')
        A = integer_design(src)
        x = example(A)
        self.assertEqual(F(x['both_squared_errors'])*F(x['tau_squared']), F(x['epsilon'])**2)
        self.assertEqual(x['outlier_count'], 1)
        self.assertGreater(F(x['mixed']['margin']), F(x['mixed']['loss']))
        self.assertEqual(gain_squared(A, 4), assess(A, [1]*len(A))[0])

    def test_outliers_and_threshold(self):
        decoder = Decoder(M)
        u = [1, 17, 17**2, 17**3]
        self.assertGreater(margin(M, u), 0)
        for i in range(7):
            for d in (-10**12, 10**12):
                y = amplitudes(M, u)
                y[i] += d
                z, v = decoder.fit(y, 1)
                self.assertEqual(v, 0)
                self.assertFalse(distance2(M, z, u))
                self.assertEqual(certificate(M, y, 1, z, 0)['error_squared_at_most'], '0')
                self.assertIsNone(certificate(M, y, 2, z, 0))
                self.assertIsNone(certificate(M, y, 1, z, margin(M, z)))
        self.assertEqual(margin(M, [0, 1, 0, 0]), 0)
        self.assertGreater(signal_norm2(M, u), 0)

    def test_exceptional_pair(self):
        # Four signals coordinates. One vector is null on the first three
        # rows, another on the last three. They give a single discrepancy.
        B = [0, 1, 2, 3]
        u = solve(M, B, [0, 0, 0, 1])
        v = solve(M, [3, 4, 5, 6], [2, 0, 0, 0])
        a, b = [[x+s*y for x, y in zip(u, v, strict=True)] for s in (1, -1)]
        self.assertTrue(distance2(M, a, b))
        left, right = amplitudes(M, a), amplitudes(M, b)
        self.assertEqual([i for i in range(7) if left[i] != right[i]], [3])
        self.assertIsNone(certificate(M, left, 1, b, 0))
        self.assertIsNone(certificate(M, left, 1, a, 0))

    def test_trimmed_loss(self):
        y = [F(1, 2), -2, 4, 37, 112, -3, 992]
        for k in (0, 1):
            z, v = Decoder(M).fit(y, k)
            self.assertEqual(v, independent_loss(M, y, k))
            self.assertEqual(v, sum(sorted(abs(x-t) for x, t in
                                             zip(y, amplitudes(M, z), strict=True))[:7-k]))

    def test_mixed_error(self):
        u = [1, 17, 17**2, 17**3]
        y = amplitudes(M, u)
        y[2] += 10**12
        eps = F(1, 10**12)
        y[0] -= eps
        z, v = Decoder(M).fit(y, 1)
        self.assertLessEqual(v, eps)
        seen = certificate(M, y, 1, z, eps)
        raw = certificate(M, y, 1, z, eps, parseval=False)
        self.assertLessEqual(distance2(M, z, u), F(seen['error_squared_at_most']))
        self.assertLessEqual(min(sum((x+s*t)**2 for x, t in zip(u, z, strict=True))
                                 for s in (-1, 1)), F(raw['error_squared_at_most']))

    def test_negative_rational_cli(self):
        path = HERE/"weights/free-4.json"
        A = read(path)["rows"]
        for token in ("-1/3", "-2e-3"):
            for i in (0, 2, 6):
                y = ["2", "3", "1", "4", "5", "6", "7"]
                y[i] = token
                args = [sys.executable, "-B", "-O", str(HERE/"sum_decode.py"), str(path),
                        "--readings", *y, "--trim", "1", "--budget", "0"]
                got = json.loads(subprocess.check_output(args))
                numbers = list(map(F, y))
                z, cost = Decoder(A).fit(numbers, 1)
                self.assertEqual(list(map(F, got["coordinates"])), z)
                self.assertEqual(F(got["trimmed_loss"]), cost)
                self.assertEqual(got["certificate"], certificate(A, numbers, 1, z, 0))

    def test_invalid_input(self):
        for y, k in [([1]*6, 0), ([0.2]*7, 0), ([True]*7, 0), ([2]*7, -1), ([2]*7, 4)]:
            with self.assertRaises(ValueError):
                Decoder(M).fit(y, k)
        with self.assertRaises(ValueError):
            Decoder(M+[M[-1]])
        with self.assertRaises(ValueError):
            certificate(M, [1]*7, 1, [0]*4, -1)
        for r in (3, 8, True):
            with self.assertRaises(ValueError):
                gain_squared(M, r)

    def test_recovery_small_noise(self):
        u = [2, 5, 3, -1]
        y = amplitudes(M, u)
        d = Decoder(M)
        tau = gain_squared(M, 4)
        eps = tau/20
        for i, s in product(range(7), (-1, 1)):
            noisy = y[:]
            noisy[i] += s*eps
            self.assertLessEqual(distance2(M, u, d.decode(noisy)), eps**2/tau)
