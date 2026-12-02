"""Exact finite tests for discounted correlation and good-leaf decoding."""

from fractions import Fraction
from itertools import product
import unittest

from overlap import Leaf, Split
from xor_discount import decode_good_leaves, discounted_value


def tensor(first, second):
    return tuple(x ^ y for y in second for x in first)


def leaf_count(tree):
    if isinstance(tree, Leaf):
        return 1
    return leaf_count(tree.zero) + leaf_count(tree.one)


def materialize(labels, bit=1):
    if len(labels) == 1:
        return Leaf(labels[0])
    return Split(bit, materialize(labels[::2], bit << 1),
                 materialize(labels[1::2], bit << 1))


class DiscountTests(unittest.TestCase):
    def test_tensor_identity_for_all_two_bit_tables(self):
        tables = tuple(product((0, 1), repeat=4))
        for gamma in (0, Fraction(1, 2), Fraction(4, 5), 1):
            factors = {table: discounted_value(table, gamma) for table in tables}
            for left, right in product(tables, repeat=2):
                self.assertEqual(discounted_value(tensor(left, right), gamma),
                                 factors[left] * factors[right])

    def test_majority_discount_and_short_certificates(self):
        majority = tuple(int(p.bit_count() >= 2) for p in range(8))
        for gamma in (Fraction(1, 2), Fraction(3, 4), Fraction(9, 10)):
            value = gamma * max(Fraction(1, 2), gamma * (1 + gamma) / 2)
            self.assertEqual(discounted_value(majority, gamma), value)

        # Stop on the first two agreeing bits, otherwise use the third bit.
        zero, one = Leaf(0), Leaf(1)
        last = Split(4, zero, one)
        gadget_tree = Split(1, Split(2, zero, last), Split(2, last, one))
        for assignment in range(8):
            self.assertEqual(gadget_tree(assignment), majority[assignment])
            decoded = decode_good_leaves(gadget_tree, 0, majority, 1, 2, assignment)
            self.assertEqual(decoded.retained_leaves, 1)
            self.assertEqual(decoded.tree(0), 0)
            strict = decode_good_leaves(gadget_tree, 0, majority, 1, 3, assignment)
            self.assertEqual(strict.retained_leaves, int(bool(assignment & 1) !=
                                                         bool(assignment & 2)))


class DecoderTests(unittest.TestCase):
    def test_exact_expectations_with_repeats_and_contraction(self):
        gadget = (0, 0, 0, 1)
        # f(x) is parity. The x0=0 branch stops early when y0=0. It also
        # repeats y0 and x0 on feasible paths. One full leaf has a wrong label.
        left_zero = Split(4, Leaf(0), Leaf(0))
        left_one = Split(8, Split(2, Leaf(1), Leaf(1)),
                        Split(1, Split(2, Leaf(1), Leaf(0)), Leaf(0)))
        right = Split(4, Split(8, Split(2, Leaf(1), Leaf(0)),
                                Split(2, Leaf(1), Leaf(0))),
                      Split(8, Split(2, Leaf(1), Leaf(0)),
                            Split(2, Leaf(0), Leaf(1))))
        tree = Split(1, Split(4, left_zero, left_one), right)

        counts = []
        errors = original_errors = bad = 0
        for y, x in product(range(4), repeat=2):
            decoded = decode_good_leaves(tree, 2, gadget, 1, 2, y)
            expected_retained = 4 if y & 1 else 2
            self.assertEqual(decoded.retained_leaves, expected_retained)
            self.assertEqual(leaf_count(decoded.tree), expected_retained)
            f = x.bit_count() & 1
            original_errors += tree(x | y << 2) != f ^ gadget[y]
            errors += decoded.tree(x) != f
            good = bool(x & 1 or y & 1)
            if good:
                self.assertEqual(decoded.tree(x), tree(x | y << 2) ^ gadget[y])
            bad += not good
            if x == 0:
                counts.append(decoded.retained_leaves)

        # There are 14 reachable leaves after removing the repeated queries.
        self.assertEqual(Fraction(sum(counts), 4), 3)
        self.assertLessEqual(Fraction(sum(counts), 4), Fraction(14, 2**2))
        self.assertEqual(Fraction(original_errors, 16), Fraction(3, 16))
        self.assertEqual(Fraction(bad, 16), Fraction(1, 4))
        self.assertEqual(Fraction(errors, 16), Fraction(5, 16))
        self.assertLessEqual(errors, original_errors + bad)

    def test_nonforcing_leaf_is_excluded_and_default_is_used(self):
        gadget = (0, 0, 0, 1)
        tree = Split(1, Leaf(0), Leaf(1))
        forced = decode_good_leaves(tree, 0, gadget, 1, 1, 0, default=1)
        self.assertEqual((forced.retained_leaves, forced.tree(0)), (1, 0))
        nonforcing = decode_good_leaves(tree, 0, gadget, 1, 1, 1, default=1)
        self.assertEqual((nonforcing.retained_leaves, nonforcing.tree(0)), (0, 1))

    def test_two_blocks_and_empty_gadget_product(self):
        base = (0, 1)
        gadget = (0, 0, 0, 1)
        tree = materialize(tensor(tensor(base, gadget), gadget))
        for assignment in range(16):
            out = decode_good_leaves(tree, 1, gadget, 2, 4, assignment)
            self.assertEqual(out.retained_leaves, 2)
            self.assertEqual(tuple(out.tree(x) for x in range(2)), base)
        empty = decode_good_leaves(materialize(base), 1, gadget, 0, 0, 0)
        self.assertEqual(empty.retained_leaves, 2)
        self.assertEqual(tuple(empty.tree(x) for x in range(2)), base)


if __name__ == "__main__":
    unittest.main()
