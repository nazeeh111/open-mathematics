import unittest
from fractions import Fraction
from unittest.mock import patch

from affine_edge import compile_affine_edge
from overlap import Leaf, Split


def _target(columns, offset, edges, point):
    flags = offset
    for i, column in enumerate(columns):
        if point & (1 << i):
            flags ^= column
    return int(flags in edges and all((point & row).bit_count() % 2 == value
                                      for row, value in edges[flags]))


class AffineEdgeTest(unittest.TestCase):
    def test_exact_correlated_pad_and_outside_query(self):
        columns = [1, 2, 1, 2, 4, 0]
        offset = 1
        edges = {
            3: [(0b100011, 1), (0b010010, 1), (0b110001, 0)],
            5: [(0b110100, 0)],
            6: [(0b000001, 0), (0b000001, 1)],
        }
        tree = compile_affine_edge(columns, offset, edges, 64, Fraction(1, 1024))
        self.assertIsInstance(tree, Split)
        self.assertEqual(tree.variable, 1 << 4)
        labels = [_target(columns, offset, edges, point) for point in range(64)]
        self.assertEqual(set(labels), {0, 1})
        self.assertEqual([tree(point) for point in range(64)], labels)

    def test_discards_large_conditional_codimension(self):
        columns = [1, 2] + [0] * 8
        edges = {3: [(1 << i, 1) for i in range(2, 10)]}
        with patch("affine_edge.compile_linear_sketch") as inner_compiler:
            tree = compile_affine_edge(columns, 0, edges, 11, Fraction(1, 2))
        inner_compiler.assert_not_called()
        self.assertEqual(tree, Leaf(0))
        mistakes = sum(_target(columns, 0, edges, point) != tree(point)
                       for point in range(1024))
        self.assertEqual(mistakes, 1)

    def test_discards_when_the_best_span_leaves_too_many_columns(self):
        columns = [1 << i for i in range(14)]
        tree = compile_affine_edge(columns, 0, {3: []}, 15, Fraction(1, 4))
        self.assertEqual(tree, Leaf(0))

    def test_zero_rank_positive_and_inconsistent_systems(self):
        self.assertEqual(compile_affine_edge([0], 3, {3: []}, 1, 1), Leaf(1))
        self.assertEqual(compile_affine_edge([0], 3, {3: [(0, 1)]}, 1, 1), Leaf(0))


if __name__ == "__main__":
    unittest.main()
