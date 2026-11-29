"""Differential checks against an independent placement enumerator."""

from functools import lru_cache
import unittest

from thin import floor_sum, thin_feasible


def maximum_by_placements(A, B, a, b):
    placements = [[] for _ in range(A * B)]
    for width, height in {(a, b), (b, a)}:
        for y in range(B - height + 1):
            for x in range(A - width + 1):
                anchor = y * A + x
                mask = sum(
                    1 << ((y + dy) * A + x + dx)
                    for dx in range(width)
                    for dy in range(height)
                )
                placements[anchor].append(mask)

    @lru_cache(None)
    def search(unavailable):
        remaining = ((1 << (A * B)) - 1) ^ unavailable
        if not remaining:
            return 0
        first = remaining & -remaining
        best = search(unavailable | first)
        for placement in placements[first.bit_length() - 1]:
            if not placement & unavailable:
                best = max(best, 1 + search(unavailable | placement))
        return best

    return search(0)


class ThinTests(unittest.TestCase):
    def test_floor_sum_with_negative_coefficients(self):
        for count in range(9):
            for modulus in range(1, 8):
                for slope in range(-9, 10):
                    for offset in range(-9, 10):
                        expected = sum(
                            (slope * i + offset) // modulus for i in range(count)
                        )
                        self.assertEqual(
                            floor_sum(count, modulus, slope, offset), expected
                        )

    def test_unrestricted_placement_oracle(self):
        for A in range(1, 8):
            for B in range(1, A + 1):
                for a in range(1, 6):
                    for b in range(a, 6):
                        if B >= a + b:
                            continue
                        expected = maximum_by_placements(A, B, a, b)
                        with self.subTest(A=A, B=B, a=a, b=b):
                            if expected:
                                self.assertTrue(thin_feasible(A, B, a, b, expected))
                            self.assertFalse(thin_feasible(A, B, a, b, expected + 1))

    def test_pinwheel_at_threshold(self):
        # A 5 by 5 pallet holds four 2 by 3 boxes around a central hole.
        self.assertEqual(maximum_by_placements(5, 5, 2, 3), 4)
        with self.assertRaises(ValueError):
            thin_feasible(5, 5, 2, 3, 4)

    def test_exponentially_many_columns(self):
        A = 6 * (1 << 1000) + 5
        optimum = 2 * (A // 3) + 1
        self.assertTrue(thin_feasible(A, 4, 2, 3, optimum))
        self.assertFalse(thin_feasible(A, 4, 2, 3, optimum + 1))


if __name__ == "__main__":
    unittest.main()
