"""Finite membership-query checks for the relevance-overlap learner."""

from random import Random
import unittest
from unittest.mock import patch

from overlap import Leaf, NoLowOverlapSplit, Split, _child_supports, learn_overlap


def internal_nodes(node):
    if isinstance(node, Leaf):
        return 0
    return 1 + internal_nodes(node.zero) + internal_nodes(node.one)


class OverlapTests(unittest.TestCase):
    def test_zero_overlap_address_tree(self):
        def target(point):
            branch = 1 if point & 1 == 0 else 2
            return (point >> branch) & 1

        hypothesis = learn_overlap(target, 4, 0, 0.1, 0.05, rng=Random(7))
        self.assertIsInstance(hypothesis, Split)
        self.assertEqual(hypothesis.variable, 1)
        self.assertEqual(internal_nodes(hypothesis), 3)
        self.assertEqual([hypothesis(p) for p in range(16)], [target(p) for p in range(16)])

    def test_positive_overlap_with_sparse_terminal_coordinates(self):
        def target(point):
            # The children share coordinate 2 and can stop at width three.
            parity_mask = 0b110100 if point & 1 else 0b001110
            return (point & parity_mask).bit_count() & 1

        hypothesis = learn_overlap(target, 6, 3, 0.2, 0.1, rng=Random(8))
        self.assertIsInstance(hypothesis, Split)
        self.assertEqual(hypothesis.variable, 1)
        self.assertEqual(internal_nodes(hypothesis.zero), 7)
        self.assertEqual(internal_nodes(hypothesis.one), 7)
        for child, expected in ((hypothesis.zero, (2, 4, 8)), (hypothesis.one, (4, 16, 32))):
            for bit in expected:
                self.assertEqual(child.variable, bit)
                child = child.zero
            self.assertIsInstance(child, Leaf)
        self.assertEqual([hypothesis(p) for p in range(64)], [target(p) for p in range(64)])

    def test_shared_rows_distinguish_child_derivatives(self):
        class FixedRows:
            def __init__(self):
                self.calls = []

            def getrandbits(self, bits):
                self.calls.append(bits)
                return 0b100

        rng = FixedRows()
        queries = []

        def target(point):
            queries.append(point)
            return int(bool(point & 0b100)) if point & 1 else int(bool(point & 0b010))

        supports = _child_supports(target, 0b1000, (1, 2, 4), 1, 1, rng)
        self.assertEqual(supports, ((2,), (4,)))
        self.assertEqual(rng.calls, [3])
        self.assertEqual(set(queries), {8, 9, 12, 13, 14, 15})

    def test_exhaustion_aborts_outside_promise(self):
        def parity(point):
            return point.bit_count() & 1

        with self.assertRaises(NoLowOverlapSplit):
            learn_overlap(parity, 4, 1, 0.2, 0.1, rng=Random(8))

    def test_width_covering_dimension_queries_each_input_once(self):
        queries = []

        def target(point):
            queries.append(point)
            return point == 2

        hypothesis = learn_overlap(target, 2, 3, 0.2, 0.1, rng=Random(9))
        self.assertEqual(queries, [0, 1, 2, 3])
        self.assertEqual([hypothesis(p) for p in range(4)], [0, 0, 1, 0])

    def test_deep_tree_build_and_evaluation(self):
        # Supply the exact derivative supports of AND to isolate tree assembly.
        def conjunction_supports(query, fixed, variables, split, samples, rng):
            return (), variables[1:]

        dimension = 1100
        full = (1 << dimension) - 1
        with patch("overlap._child_supports", conjunction_supports):
            hypothesis = learn_overlap(lambda p: int(p == full), dimension, 0, 0.1, 0.1)
        self.assertEqual(hypothesis(full), 1)
        self.assertEqual(hypothesis(full ^ (1 << (dimension - 1))), 0)


if __name__ == "__main__":
    unittest.main()
