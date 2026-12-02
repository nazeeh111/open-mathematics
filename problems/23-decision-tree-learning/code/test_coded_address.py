"""Finite checks of hidden coded addressing and exact population lookahead."""
from fractions import Fraction
from functools import cache
from itertools import permutations, product
import unittest

from coded_address import _fit_literals, disagreement, learn_coded_address
from orbit_learner import Tree


def addressed(x, address_bits, columns, offset, data, signs):
    index = offset
    for i, column in zip(address_bits, columns):
        if x & (1 << i):
            index ^= column
    return ((x >> data[index]) ^ (signs >> index)) & 1


def root_scores(n, oracle, horizon):
    """Enumerate every adaptive continuation using optimal substructure."""
    @cache
    def best(points, unused, depth):
        if not depth:
            mean = Fraction(sum(1-2*oracle(x) for x in points), len(points))
            return mean**2
        return max(split(points, unused, depth, i) for i in unused)

    def split(points, unused, depth, i):
        remaining = tuple(j for j in unused if j != i)
        return sum(best(tuple(x for x in points if (x >> i) & 1 == value),
                        remaining, depth-1) for value in (0, 1)) / 2

    return [split(tuple(range(1 << n)), tuple(range(n)), horizon, i)
            for i in range(n)]


class CodedAddress(unittest.TestCase):
    def test_permutations_offsets_and_output_signs(self):
        for coords in permutations(range(4)):
            for offset, signs in product(range(2), range(4)):
                def f(x):
                    return addressed(x, coords[:2], (1, 1), offset, coords[2:], signs)
                tree = learn_coded_address(4, 8, f)
                self.assertTrue(all(tree(x) == f(x) for x in range(16)))

    def test_irrelevant_and_zero_columns(self):
        def f(x):
            return addressed(x, (3, 5, 0, 6), (3, 0, 3, 2), 3, (2, 4, 8, 1), 0b0110)
        tree = learn_coded_address(10, 16, f)
        self.assertTrue(all(tree(x) == f(x) for x in range(1024)))

    def test_signed_literal_and_budget(self):
        tree = learn_coded_address(3, 2, lambda x: 1 ^ ((x >> 2) & 1))
        self.assertEqual(tree.leaves(), 2)
        self.assertTrue(all(tree(x) == 1 ^ ((x >> 2) & 1) for x in range(8)))
        def f(x):
            return addressed(x, (0, 1), (1, 1), 0, (2, 3), 0)
        with self.assertRaises(ValueError):
            learn_coded_address(4, 1, f)

    def test_competing_anchor_candidates(self):
        def f(x):
            return addressed(x, (8, 4, 6, 5), (5, 4, 2, 1), 0,
                             (7, 0, 9, 1, 2, 11, 10, 3), 134)
        # The first sensitive coordinate that yields a well-formed table
        # supplies an incorrect tree. A later candidate must displace it.
        n = 12
        masks = [sum(1 << i for i in range(n) if ((i+1) >> p) & 1)
                 for p in range(n.bit_length())]
        bad = _fit_literals(n, (0, 4, 7, 8), masks, f)
        tree = learn_coded_address(n, 32, f)
        x = disagreement(bad, tree)
        self.assertIsNotNone(x)
        self.assertNotEqual(bad(x), f(x))
        self.assertTrue(all(tree(x) == f(x) for x in range(1 << n)))

    def test_disagreement_on_different_root_orders(self):
        low = Tree(label=0)
        high = Tree(label=1)
        first = Tree(bit=0, zero=low, one=Tree(bit=1, zero=low, one=high))
        second = Tree(bit=1, zero=low, one=Tree(bit=0, zero=low, one=high))
        self.assertIsNone(disagreement(first, second))
        self.assertEqual(disagreement(first, low), 3)

    def test_adaptive_gini_lookahead_gap(self):
        def f(x):
            return addressed(x, (0, 1, 2), (1, 1, 1), 0, (3, 4), 0)
        for horizon in (1, 2):
            scores = root_scores(5, f, horizon)
            self.assertEqual(scores[:3], [Fraction(horizon-1, 4)] * 3)
            self.assertEqual(scores[3:], [Fraction(horizon, 4)] * 2)
