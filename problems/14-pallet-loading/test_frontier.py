"""Compare the profile solver to an independent exact placement oracle."""

import unittest

from frontier import frontier_maximum
from test_thin import maximum_by_placements


class FrontierTests(unittest.TestCase):
    def test_placement_oracle(self):
        for A in range(1, 8):
            for B in range(1, min(A, 4) + 1):
                for a in range(1, 6):
                    for b in range(a, 6):
                        with self.subTest(A=A, B=B, a=a, b=b):
                            self.assertEqual(
                                frontier_maximum(A, B, a, b),
                                maximum_by_placements(A, B, a, b),
                            )

    def test_scaling_and_zero_height(self):
        factor = 1 << 256
        self.assertEqual(
            frontier_maximum(6 * factor - 1, 5 * factor, 2 * factor, 3 * factor), 4
        )
        self.assertEqual(
            frontier_maximum(factor - 1, 5 * factor, 2 * factor, 3 * factor), 0
        )

    def test_single_orientation(self):
        long_side = (1 << 1000) + 1
        self.assertEqual(frontier_maximum(7 * long_side, 3, 2, long_side), 7)
        self.assertEqual(frontier_maximum(3, 7 * long_side, long_side, 2), 7)

    def test_long_pallet_with_mixed_orientations(self):
        width = (1 << 1000) + 1
        # Every cell can be covered except one on a board of odd area.
        self.assertEqual(frontier_maximum(width, 3, 1, 2), 3 * width // 2)


if __name__ == "__main__":
    unittest.main()
