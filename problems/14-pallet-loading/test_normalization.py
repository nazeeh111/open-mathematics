"""Differential checks for count-preserving normalization."""

from functools import lru_cache
from random import Random
import unittest

from normalization import normalize_count
from test_thin import maximum_by_placements


packing_maximum = lru_cache(None)(maximum_by_placements)


class NormalizationTests(unittest.TestCase):
    def test_preserves_threshold_against_exhaustive_placements(self):
        for A in range(1, 7):
            for B in range(1, A + 1):
                for a in range(1, 6):
                    for b in range(1, a + 1):
                        optimum = packing_maximum(A, B, a, b)
                        for n in {1, max(1, optimum), optimum + 1}:
                            with self.subTest(A=A, B=B, a=a, b=b, n=n):
                                new_A, new_B, new_a, new_b, new_n = normalize_count(
                                    A, B, a, b, n
                                )
                                self.assertEqual(new_n, n)
                                self.assertLessEqual(max(new_a, new_b), 2 * n)
                                self.assertLessEqual(max(new_A, new_B), 2 * n * n)
                                new_optimum = packing_maximum(new_A, new_B, new_a, new_b)
                                self.assertEqual(new_optimum >= n, optimum >= n)

    def test_preserves_every_truncated_chain_comparison(self):
        random = Random(5237)
        for _ in range(200):
            a = random.randrange(1, 300)
            b = random.randrange(1, a + 1)
            n = random.randrange(1, 21)
            A = random.randrange(b, 2 * a * n)
            B = random.randrange(b, 2 * a * n)
            new_A, new_B, new_a, new_b, _ = normalize_count(A, B, a, b, n)
            for i in range(n + 1):
                for j in range(n + 1 - i):
                    self.assertEqual(i * a + j * b <= A, i * new_a + j * new_b <= new_A)
                    self.assertEqual(i * a + j * b <= B, i * new_a + j * new_b <= new_B)

    def test_huge_binary_threshold(self):
        n = 1 << 1024
        a, b = 3 * n + 23, n + 27
        new_A, new_B, new_a, new_b, new_n = normalize_count(a * n, b, b, a, n)
        self.assertEqual(new_n, n)
        self.assertEqual(new_A, n * new_a)
        self.assertEqual(new_B, new_b)
        self.assertLess(new_b, new_a)
        self.assertLessEqual(new_a, 2 * n)

    def test_returns_positive_no_instance_when_dimension_is_too_small(self):
        self.assertEqual(normalize_count(100, 1, 2, 3, 1), (1, 1, 2, 1, 1))

    def test_rejects_nonpositive_inputs(self):
        for index in range(5):
            for invalid in (0, -1):
                arguments = [3, 3, 2, 1, 1]
                arguments[index] = invalid
                with self.subTest(index=index, value=invalid):
                    with self.assertRaises(ValueError):
                        normalize_count(*arguments)


if __name__ == "__main__":
    unittest.main()
