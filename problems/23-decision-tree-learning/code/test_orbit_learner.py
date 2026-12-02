"""Run from the code directory with python3 -m unittest -v test_orbit_learner."""

from fractions import Fraction
from functools import cache
import random
import unittest

from orbit_learner import Partition, discover, learn, learn_from_queries, state_count


def target(x):
    parity = (x & 3).bit_count() & 1
    count = (x >> 2).bit_count()
    return 1 if parity and count >= 1 else -1


class OrbitLearnerTest(unittest.TestCase):
    def test_exact_mixed_partition_matches_direct_optimizer(self):
        partition = Partition(((0, 1),), ((2, 3),))
        epsilon = Fraction(1, 2)
        size = 8
        tree = learn(4, target, partition, epsilon, size, exact=True)
        self.assertEqual(state_count(partition), 18)

        def all_costs(points, parity_pending, seen):
            errors = min(sum(target(x) == label for x in points) for label in (-1, 1))
            costs = {(errors, 1)}
            if parity_pending:
                even = tuple(x for x in points if (x & 3).bit_count() % 2 == 0)
                odd = tuple(x for x in points if (x & 3).bit_count() % 2 == 1)
                costs.update((e1 + e2, 2 * (l1 + l2))
                             for e1, l1 in all_costs(even, False, seen)
                             for e2, l2 in all_costs(odd, False, seen))
            if seen < 2:
                left = tuple(x for x in points if not x >> (2 + seen) & 1)
                right = tuple(x for x in points if x >> (2 + seen) & 1)
                costs.update((e1 + e2, l1 + l2)
                             for e1, l1 in all_costs(left, parity_pending, seen + 1)
                             for e2, l2 in all_costs(right, parity_pending, seen + 1))
            return costs

        def cost(errors, leaves):
            return Fraction(errors, 16) + epsilon * leaves / (4 * size)

        errors = sum(tree(x) != target(x) for x in range(16))
        self.assertEqual(cost(errors, tree.leaves()), min(
            cost(errors, leaves) for errors, leaves in all_costs(tuple(range(16)), True, 0)
        ))

    def test_normalized_cost_matches_unrestricted_tree_minimum(self):
        # All 64 sign tables on the six orbits of a parity pair and a swap pair.
        partition = Partition(((0, 1),), ((2, 3),))
        inputs = tuple(range(16))
        for labels in range(64):
            def sign(x):
                orbit = 3 * ((x & 3).bit_count() % 2) + (x >> 2).bit_count()
                return 1 if labels >> orbit & 1 else -1

            for size in (1, 4, 16):
                penalty = Fraction(1, 8 * size)

                @cache
                def minimum(points, available):
                    ones = sum(sign(x) == 1 for x in points)
                    best = Fraction(min(ones, len(points) - ones), 16) + penalty
                    for bit in available:
                        rest = tuple(i for i in available if i != bit)
                        children = [tuple(x for x in points if (x >> bit & 1) == v)
                                    for v in (0, 1)]
                        best = min(best, sum(minimum(child, rest) for child in children))
                    return best

                tree = learn(4, sign, partition, Fraction(1, 2), size, exact=True)
                errors = sum(tree(x) != sign(x) for x in inputs)
                self.assertEqual(Fraction(errors, 16) + penalty * tree.leaves(),
                                 minimum(inputs, tuple(range(4))))

    def test_orbit_means_on_noninvariant_oracle(self):
        tree = learn(3, lambda x: 1 if x & 1 else -1,
                     Partition((), ((0, 1, 2),)), 0.25, 8, exact=True)
        predicted = [tree(x) for x in range(8)]
        expected = [1 if x.bit_count() >= 2 else -1 for x in range(8)]
        self.assertEqual(predicted, expected)

    def test_seeded_sampling_and_discovery(self):
        partition = discover(4, target, 2, 0.05, rng=random.Random(100))
        self.assertEqual(partition, Partition(((0, 1),), ((2, 3),)))
        inferred = discover(4, target, None, 0.05, rng=random.Random(100))
        self.assertEqual(inferred, partition)
        tree = learn(4, target, partition, 0.5, 8, rng=random.Random(200))
        self.assertEqual([tree(x) for x in range(16)], [target(x) for x in range(16)])


    def test_end_to_end_without_partition(self):
        tree = learn_from_queries(4, target, 0.5, 8, rng=random.Random(314))
        self.assertEqual([tree(x) for x in range(16)], [target(x) for x in range(16)])
        self.assertLessEqual(tree.leaves(), 64)


if __name__ == "__main__":
    unittest.main()
