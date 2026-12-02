"""Exact truth-table checks for the antipodal partition and XOR copies."""

from functools import cache
from itertools import product
from math import comb
import unittest


ANTIPODAL = tuple(int(point in (3, 4)) for point in range(8))
# Each entry specifies a mask of queried coordinates, their values, and the label.
CELLS = (
    (0b110, 0b000, 0),
    (0b011, 0b010, 0),
    (0b101, 0b101, 0),
    (0b111, 0b011, 1),
    (0b111, 0b100, 1),
)


def point_masks(labels):
    """Encode the truth table and each coordinate's one set as bit masks."""
    width = (len(labels) - 1).bit_length()
    positive = sum(label << point for point, label in enumerate(labels))
    one_sets = tuple(
        sum(1 << point for point in range(len(labels)) if point >> bit & 1)
        for bit in range(width)
    )
    return (1 << len(labels)) - 1, positive, one_sets


def split(points, one_sets):
    for one_set in one_sets:
        zero, one = points & ~one_set, points & one_set
        if zero and one:
            yield zero, one


def minimum_exact_leaves(labels):
    all_points, positive, one_sets = point_masks(labels)

    @cache
    def visit(points):
        if points & positive in (0, points):
            return 1
        return min(visit(left) + visit(right) for left, right in split(points, one_sets))

    return visit(all_points)


def maximum_resolved_counts(labels, depth):
    """Maximize the number of points reaching a constant subcube by each depth.

    Each DP call tries every effective coordinate test, keeping the two
    child policies independent. Only the truth table determines whether
    a subcube is constant. The DP does not inspect the block structure.
    """
    all_points, positive, one_sets = point_masks(labels)

    @cache
    def visit(points):
        if points & positive in (0, points):
            return (points.bit_count(),) * (depth + 1)

        best = [0] * (depth + 1)
        for left, right in split(points, one_sets):
            left_counts, right_counts = visit(left), visit(right)
            for budget in range(1, depth + 1):
                resolved = left_counts[budget - 1] + right_counts[budget - 1]
                best[budget] = max(best[budget], resolved)
        return tuple(best)

    return visit(all_points)


def xor_table(blocks):
    return tuple(
        sum(ANTIPODAL[point >> (3 * block) & 7] for block in range(blocks)) % 2
        for point in range(1 << (3 * blocks))
    )


def partition_product(blocks):
    for cells in product(CELLS, repeat=blocks):
        mask = sum(cell[0] << (3 * block) for block, cell in enumerate(cells))
        value = sum(cell[1] << (3 * block) for block, cell in enumerate(cells))
        yield mask, value, sum(cell[2] for cell in cells) % 2


class PartitionPenaltyTests(unittest.TestCase):
    def test_three_bit_partition_and_exact_tree(self):
        self.assertEqual(len(CELLS), 5)
        self.assertEqual(minimum_exact_leaves(ANTIPODAL), 6)

    def test_labeled_partition_products_cover_each_point_exactly_once(self):
        for blocks in range(1, 4):
            cells = tuple(partition_product(blocks))
            self.assertEqual(len(cells), 5**blocks)
            for point, expected in enumerate(xor_table(blocks)):
                labels = [label for mask, value, label in cells if point & mask == value]
                with self.subTest(blocks=blocks, point=point):
                    self.assertEqual(labels, [expected])

    def test_xor_resolution_by_depth_up_to_three_blocks(self):
        for blocks in range(1, 4):
            largest_depth = 3 * blocks
            actual = maximum_resolved_counts(xor_table(blocks), largest_depth)
            for depth, count in enumerate(actual):
                binomial_numerator = sum(
                    comb(blocks, successes) for successes in range(blocks + 1)
                    if 2 * blocks + successes <= depth
                )
                with self.subTest(blocks=blocks, depth=depth):
                    self.assertEqual(count, (1 << (2 * blocks)) * binomial_numerator)


if __name__ == "__main__":
    unittest.main()
