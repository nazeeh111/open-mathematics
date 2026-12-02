"""Finite comparisons of sketch compilation with unrestricted ordinary trees."""

from fractions import Fraction
from functools import cache
from itertools import product
import unittest

from linear_sketch import compile_linear_sketch, optimize_linear_sketch
from overlap import Leaf


def full_table(columns, labels):
    out = []
    for point in range(1 << len(columns)):
        syndrome = 0
        for axis, column in enumerate(columns):
            if point & (1 << axis):
                syndrome ^= column
        out.append(labels[syndrome])
    return tuple(out)


@cache
def unrestricted_value(table, depth, penalty):
    minority = min(sum(table), len(table) - sum(table))
    best = Fraction(minority, len(table)) + penalty
    if depth > 0:
        for axis in range((len(table) - 1).bit_length()):
            bit = 1 << axis
            zero = tuple(label for i, label in enumerate(table) if not i & bit)
            one = tuple(label for i, label in enumerate(table) if i & bit)
            value = (unrestricted_value(zero, depth - 1, 2 * penalty)
                     + unrestricted_value(one, depth - 1, 2 * penalty)) / 2
            best = min(best, value)
    return best


def tree_stats(tree, unqueried):
    if isinstance(tree, Leaf):
        return 1, 0
    bit = tree.variable
    if not bit or bit & (bit - 1) or not bit & unqueried:
        raise AssertionError("tree must query single original bits without repeats")
    zero_leaves, zero_depth = tree_stats(tree.zero, unqueried ^ bit)
    one_leaves, one_depth = tree_stats(tree.one, unqueried ^ bit)
    return zero_leaves + one_leaves, 1 + max(zero_depth, one_depth)


class SketchCompilerTests(unittest.TestCase):
    def check_optimum(self, columns, labels, depth, penalty):
        table = full_table(columns, labels)
        result = optimize_linear_sketch(columns, labels, depth, penalty)
        leaves, actual_depth = tree_stats(result.tree, len(table) - 1)
        misses = sum(result.tree(i) != label for i, label in enumerate(table))
        self.assertEqual(result.uniform_error, Fraction(misses, len(table)))
        self.assertEqual(result.leaves, leaves)
        self.assertLessEqual(actual_depth, depth)
        self.assertEqual(result.objective, result.uniform_error + penalty * leaves)
        self.assertEqual(result.objective, unrestricted_value(table, depth, penalty))

    def test_all_rank_two_three_column_sketches(self):
        penalties = (Fraction(0), Fraction(1, 40), Fraction(1, 8))
        for columns in product(range(4), repeat=3):
            if len(set(columns) - {0}) < 2:
                continue
            for labels in product((0, 1), repeat=4):
                for depth, penalty in product(range(4), penalties):
                    self.check_optimum(columns, labels, depth, penalty)

    def test_dense_repeated_columns_and_nonzero_shifts(self):
        sketches = ((7, 3, 5, 6, 7, 3), (7, 6, 5, 7, 4, 5),
                    (1, 1, 1, 1, 2, 7), (0, 6, 7, 1, 4, 5))
        for columns in sketches:
            for labels in ((1, 0, 0, 1, 1, 1, 0, 0), (0, 0, 0, 1, 0, 0, 0, 1),
                           (0, 0, 1, 0, 1, 1, 1, 0)):
                for depth, penalty in product(range(7), (Fraction(0), Fraction(1, 100))):
                    self.check_optimum(columns, labels, depth, penalty)

    def test_block_assignments_in_same_coset_shift_future_labels(self):
        columns = (1, 2, 3, 4)
        labels = (0, 0, 0, 1) * 2
        penalty = Fraction(1, 100)
        result = optimize_linear_sketch(columns, labels, 4, penalty)
        self.assertEqual(result.leaves, 6)
        self.assertEqual(result.uniform_error, 0)
        self.assertEqual(tuple(result.tree(i) for i in range(16)), full_table(columns, labels))
        self.assertEqual(result.tree(2), 0)
        self.assertEqual(result.tree(4), 1)

    def test_budget_wrapper_with_truncation(self):
        dimension = 12
        columns = (1 << (dimension - 1),) + tuple(1 << j for j in range(dimension - 1))
        labels = tuple(int(value == 0) for value in range(1 << dimension))
        budget = dimension + 1
        epsilon = Fraction(1, 4)
        result = compile_linear_sketch(columns, labels, budget, epsilon)
        leaves, depth = tree_stats(result.tree, (1 << dimension) - 1)
        error = Fraction(sum(result.tree(i) != label for i, label in
                             enumerate(full_table(columns, labels))), 1 << dimension)
        self.assertEqual(error, result.uniform_error)
        self.assertEqual(leaves, result.leaves)
        self.assertLessEqual(depth, result.depth_limit)
        self.assertLessEqual(result.objective, epsilon / 2)
        self.assertLessEqual(leaves, 2 * budget)

    def test_rank_zero_and_invalid_rank(self):
        result = compile_linear_sketch((0, 0), (1,), 1, Fraction(1, 8))
        self.assertIsInstance(result.tree, Leaf)
        self.assertEqual(result.tree.label, 1)
        self.assertEqual(result.uniform_error, 0)
        with self.assertRaisesRegex(ValueError, "span"):
            optimize_linear_sketch((1, 1), (0, 0, 0, 1), 2, Fraction(1, 8))


if __name__ == "__main__":
    unittest.main()
