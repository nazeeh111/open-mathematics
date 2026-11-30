"""Verify the explicit packings and the 20-row frontier cycle exactly."""

import unittest

from fractional import (
    ALL_VACANCIES,
    ORIENTATIONS,
    PERIOD,
    SEED_HEIGHT,
    WIDTH,
    fractional_seed,
    frontier_checkpoints,
    integer_seed,
    tiled_strip,
)


class FractionalGapTests(unittest.TestCase):
    def coverage(self, placements, height):
        grid = [[0] * WIDTH for _ in range(height)]
        total = 0
        seen = set()
        for x, y, width, depth, weight in placements:
            self.assertNotIn((x, y, width, depth), seen)
            seen.add((x, y, width, depth))
            self.assertIn((width, depth), ORIENTATIONS)
            self.assertIn(weight, (1, 2, 4))
            self.assertTrue(0 <= x <= WIDTH - width)
            self.assertTrue(0 <= y <= height - depth)
            total += weight
            for row in grid[y:y + depth]:
                for column in range(x, x + width):
                    row[column] += weight
        self.assertTrue(all(0 <= count <= 4 for row in grid for count in row))
        return grid, total

    def test_quarter_weight_certificate(self):
        grid, total = self.coverage(fractional_seed(), SEED_HEIGHT)
        self.assertEqual(total, 4 * 35)
        self.assertEqual(
            grid,
            [[2 if x in (10, 11) and y in (10, 11, 20, 21) else 4
              for x in range(WIDTH)] for y in range(SEED_HEIGHT)],
        )

    def test_integer_lower_bound(self):
        placements = list(integer_seed())
        self.assertEqual(len(placements), 34)
        self.assertTrue(all(weight == 4 for *_, weight in placements))
        self.coverage(placements, SEED_HEIGHT)

    def test_extension_strip_and_fractional_upper_bound(self):
        grid, total = self.coverage(tiled_strip(0), PERIOD)
        self.assertEqual(total, 4 * 22)
        self.assertEqual(grid, [[4] * WIDTH for _ in range(PERIOD)])
        self.assertEqual(
            sum((x + y) % 5 == 4 for x in range(WIDTH) for y in range(SEED_HEIGHT)),
            4 * 35,
        )
        self.assertEqual(
            sum((x + y) % 5 == 4 for x in range(WIDTH) for y in range(PERIOD)),
            4 * 22,
        )

    def test_frontier_cycle_excludes_target(self):
        seed, extension = frontier_checkpoints()
        self.assertEqual(len(seed), 76)
        self.assertSetEqual(seed, extension)
        self.assertNotIn((0, ALL_VACANCIES), seed)


if __name__ == "__main__":
    unittest.main()
