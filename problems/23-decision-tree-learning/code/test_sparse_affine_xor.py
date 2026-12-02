"""Finite tests for sparse affine XOR compilation."""

from fractions import Fraction
from unittest import TestCase
from unittest.mock import patch

from overlap import Leaf, Split
from sparse_affine_xor import compile_sparse_affine_xor


class SparseAffineXORTests(TestCase):
    def test_rare_high_rank_affine_factor_never_builds_image_table(self):
        width = 80
        offset = 1 << 100
        columns = tuple(1 << (i + 10) for i in range(width))
        positives = {offset ^ columns[0], 0}
        with patch("sparse_affine_xor.compile_linear_sketch") as compiler:
            tree = compile_sparse_affine_xor([(columns, offset, positives)],
                                             width + 1, Fraction(1, 8))
        compiler.assert_not_called()
        self.assertEqual(tree, Leaf(0))

    def test_correlated_nonrare_sketches_and_concatenated_positions(self):
        first = (0b1010, 0b0110, 0b1100, 0)
        second = (0b1100, 0b1010, 0b0110)
        factors = [
            (first, 0b10000, {0b10000, 0b10110, 0b11111}),
            ((), 0b10000, {0b10000}),
            (second, 0b0100, {0b0100, 0b1111}),
        ]
        leaf_budget = 32
        epsilon = Fraction(1, 16)
        tree = compile_sparse_affine_xor(factors, leaf_budget, epsilon)

        n = len(first) + len(second)
        errors = 0
        for point in range(1 << n):
            label = 0
            bit = 0
            for columns, offset, positives in factors:
                syndrome = offset
                for column in columns:
                    if point & (1 << bit):
                        syndrome ^= column
                    bit += 1
                label ^= syndrome in positives
            errors += tree(point) != label
        self.assertLessEqual(errors, epsilon * (1 << n))

        work = [tree]
        leaves = 0
        internal_ids = set()
        while work:
            node = work.pop()
            if isinstance(node, Split):
                self.assertNotIn(id(node), internal_ids)
                internal_ids.add(id(node))
                self.assertIn(node.variable, [1 << i for i in range(n) if i != 3])
                work.extend((node.zero, node.one))
            else:
                leaves += 1
        self.assertLessEqual(leaves, leaf_budget ** 3)

    def test_empty_xor_constant_and_output_guard(self):
        self.assertEqual(compile_sparse_affine_xor([], 1, Fraction(1, 8)), Leaf(0))
        factors = [((1,), 0, {1})] * 4
        with self.assertRaisesRegex(ValueError, "global leaf limit"):
            compile_sparse_affine_xor(factors, 2, Fraction(1, 8))

    def test_factor_budget_exhaustion(self):
        parity = ((1,) * 8, 0, {1})
        with self.assertRaisesRegex(ValueError, "factor could not be compiled"):
            compile_sparse_affine_xor([parity], 1, Fraction(1, 8))
