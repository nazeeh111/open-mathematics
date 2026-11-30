"""Independent placement search and direct checks of the four-arm construction."""

from math import gcd
import unittest

from one_vacancy import find_hole, one_vacancy_grids
from test_thin import maximum_by_placements


class OneVacancyTests(unittest.TestCase):
    def assert_grid_mask(self, A, B, a, b, hole):
        grids = one_vacancy_grids(A, B, a, b, *hole)
        self.assertIsNotNone(grids)
        self.assertLessEqual(len(grids), 8)
        covered = set()
        for x, y, width, height, tile_width, tile_height in grids:
            self.assertIn((tile_width, tile_height), ((a, b), (b, a)))
            self.assertEqual(width % tile_width, 0)
            self.assertEqual(height % tile_height, 0)
            self.assertGreater(min(width, height), 0)
            cells = {
                (i, j)
                for i in range(x, x + width)
                for j in range(y, y + height)
            }
            self.assertTrue(covered.isdisjoint(cells))
            covered.update(cells)
        self.assertEqual(
            covered,
            {(x, y) for x in range(A) for y in range(B)} - {hole},
        )

    def test_free_hole_against_exhaustive_placements(self):
        for A in range(1, 10):
            for B in range(1, A + 1):
                for a in range(2, 6):
                    for b in range(a + 1, 7):
                        n, remainder = divmod(A * B, a * b)
                        if gcd(a, b) != 1 or n == 0 or remainder != 1:
                            continue
                        with self.subTest(A=A, B=B, a=a, b=b):
                            hole = find_hole(A, B, a, b)
                            self.assertEqual(
                                hole is not None,
                                maximum_by_placements(A, B, a, b) == n,
                            )
                            if hole is not None:
                                self.assert_grid_mask(A, B, a, b, hole)

    def test_sign_cases_and_specified_positions(self):
        self.assert_grid_mask(7, 7, 3, 4, (3, 3))
        self.assert_grid_mask(25, 37, 3, 4, (12, 24))
        self.assert_grid_mask(23, 23, 3, 4, (11, 11))
        self.assert_grid_mask(5, 5, 2, 3, (2, 2))
        self.assertEqual(find_hole(5, 5, 2, 3), (2, 2))
        self.assertIsNone(find_hole(13, 13, 3, 4))
        self.assertIsNone(one_vacancy_grids(25, 25, 3, 4, 0, 12))
        self.assertIsNone(one_vacancy_grids(25, 25, 3, 4, 11, 12))
        self.assertEqual(one_vacancy_grids(1, 1, 2, 3, 0, 0), ())

    def test_binary_large_dimensions(self):
        a = 1 << 1024
        b = a + 1
        A = 2 * a * b + 1
        hole = find_hole(A, A, a, b)
        self.assertEqual(hole, (a * b, a * b))
        grids = one_vacancy_grids(A, A, a, b, *hole)
        self.assertEqual(
            sum(width * height for _, _, width, height, _, _ in grids),
            A * A - 1,
        )


if __name__ == "__main__":
    unittest.main()
