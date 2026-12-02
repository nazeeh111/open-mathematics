"""From this directory run python3 -m unittest -v test_address_mask."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
import random
import unittest

from address_mask import AddressMask, AddressMatrix, InverseRestriction, recover_with_learner, verified_matrix
from orbit_learner import Tree


class AddressMaskTests(unittest.TestCase):
    def test_reproducible_dimension_16_certificate(self):
        matrix = verified_matrix(16, 128, 16, rng=random.Random(20261202), attempts=1)
        weight = matrix.minimum_row_weight()
        self.assertGreaterEqual(weight, 19)
        self.assertEqual(matrix.rank_after_deleting(set(range(18))), 16)
        print(f"Seeded d=16, L=128 minimum nonzero row-combination weight: {weight}")

    def test_four_trial_recovery_on_toy_with_truth_table_learner(self):
        # The small mask exercises the decoder, not the logarithmic-depth promise.
        mask = AddressMask(2, AddressMatrix(1, (1,)))
        original = lambda x: 1 if x == 3 else -1
        calls = []

        def learner(width, query, budget, error):
            calls.append((width, budget, error))

            def build(bit, point):
                if bit == width:
                    return Tree(label=query(point))
                return Tree(bit=bit, zero=build(bit + 1, point),
                            one=build(bit + 1, point | (1 << bit)))

            return build(0, 0)

        result = recover_with_learner(mask, original, 3, 0.25, learner, random.Random(18))
        self.assertEqual(calls, [(4, 48, 0.25 / 16)] * 4)
        self.assertEqual([result(x) for x in range(4)], [original(x) for x in range(4)])

    def test_small_rank_survival_and_exact_affine_laws(self):
        matrix = AddressMatrix(3, tuple(range(1, 8)))
        self.assertEqual(matrix.minimum_row_weight(), 4)
        for count in range(4):
            for deleted in combinations(range(7), count):
                self.assertEqual(matrix.rank_after_deleting(deleted), 3)
        for raw_restriction in product((-1, 0, 1), repeat=7):
            fixed = {i: b for i, b in enumerate(raw_restriction) if b >= 0}
            raw_points = [
                raw for raw in range(128)
                if all(raw >> i & 1 == b for i, b in fixed.items())
            ]
            counts = Counter(matrix.address(raw) for raw in raw_points)
            law = matrix.conditional_address_law(fixed)
            self.assertEqual(law, {a: Fraction(c, len(raw_points)) for a, c in counts.items()})
            if len(fixed) <= 3:
                self.assertEqual(law, dict.fromkeys(range(8), Fraction(1, 8)))

    def test_raw_transform_laws_with_at_most_one_prior_fix(self):
        # The simplex matrix maintains rank when the prior fix and a
        # transform's at most two coordinates are all conditioned on.
        matrix = AddressMatrix(3, tuple(range(1, 8)))
        prior_restrictions = [{}] + [{i: b} for i in range(7) for b in (0, 1)]
        for prior in prior_restrictions:
            for i, j in combinations(range(7), 2):
                untouched = set((i, j)).isdisjoint(prior)
                if not untouched:
                    continue
                for a, b in product((0, 1), repeat=2):
                    fixed = {**prior, i: a, j: b}
                    deltas = (1 << i, 1 << j, (1 << i) | (1 << j),
                              ((1 << i) | (1 << j)) if a != b else 0)
                    for delta in deltas:
                        observed = Counter(
                            (matrix.address(raw), matrix.address(raw ^ delta))
                            for raw in range(128)
                            if all(raw >> index & 1 == bit for index, bit in fixed.items())
                        )
                        offset = matrix.address(delta)
                        self.assertEqual(observed, Counter({
                            (index, index ^ offset): 2 ** (7 - len(fixed) - 3)
                            for index in range(8)
                        }))

    def test_inverse_restrictions_and_average_error(self):
        # d=2 toy tests decoding, without the d=16 distance guarantee.
        mask = AddressMask(3, AddressMatrix(2, (1, 2, 3)))

        def target(point):
            return 1 - 2 * ((point & 0b101).bit_count() & 1)

        def branch(bit, zero, one):
            return Tree(bit=bit, zero=zero, one=one)

        positive, negative = Tree(label=1), Tree(label=-1)
        hypothesis = branch(
            6, branch(3, negative, branch(0, positive, negative)),
            branch(8, branch(1, negative, positive), positive),
        )
        masked = mask.oracle(target)
        masked_errors = sum(hypothesis(x) != masked(x) for x in range(1 << mask.width))
        decoded_errors = 0
        for a, b, dummy in product(range(8), range(8), range(2)):
            restriction = InverseRestriction(a, b, dummy)
            tree = mask.decode(hypothesis, restriction)
            self.assertLessEqual(tree.leaves(), 4 * hypothesis.leaves())
            for x in range(1 << mask.n):
                lifted = mask.lift(x, restriction)
                self.assertEqual(tree(x), hypothesis(lifted) * masked(lifted) * target(x))
                decoded_errors += tree(x) != target(x)
        self.assertEqual(masked_errors, decoded_errors)


if __name__ == "__main__":
    unittest.main()
