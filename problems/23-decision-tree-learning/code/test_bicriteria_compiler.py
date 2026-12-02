"""Run with python3 -m unittest -v test_bicriteria_compiler."""

from fractions import Fraction
from functools import cache
import random
import unittest
from overlap import Leaf

from bicriteria_compiler import Restriction, compile_from_tester, compile_from_value, compile_tree, compiler_parameters


def leaf_count(tree):
    return 1 if isinstance(tree, Leaf) else leaf_count(tree.zero) + leaf_count(tree.one)


def exact_error_estimator(n, oracle):
    """Independent integer optimum on each input subcube and leaf budget."""
    @cache
    def optimal_mistakes(points, budget):
        positives = sum(oracle(point) == 1 for point in points)
        best = min(positives, len(points) - positives)
        if budget <= 1 or best == 0:
            return best
        for bit in range(n):
            left = tuple(point for point in points if not point >> bit & 1)
            right = tuple(point for point in points if point >> bit & 1)
            if not left or not right:
                continue
            for split in range(1, budget):
                best = min(best, optimal_mistakes(left, split)
                           + optimal_mistakes(right, budget - split))
        return best

    def estimate(restriction, budget):
        points = tuple(point for point in range(1 << n)
                       if point & restriction.fixed == restriction.ones)
        return Fraction(optimal_mistakes(points, budget), len(points))

    return estimate


class BicriteriaCompilerTests(unittest.TestCase):
    def test_exact_estimator_on_address_tree(self):
        def target(point):
            return 1 if point >> (1 + (point & 1)) & 1 else -1

        estimate = exact_error_estimator(3, target)
        self.assertEqual(estimate(Restriction(), 3), Fraction(1, 4))
        self.assertEqual(estimate(Restriction(), 4), 0)
        tree = compile_tree(3, target, estimate, 4, Fraction(1, 2), exact=True)
        self.assertEqual([tree(x) for x in range(8)], [target(x) for x in range(8)])
        self.assertEqual(leaf_count(tree), 4)

    def test_optimistic_estimator_expands_with_slack_budget(self):
        def parity(point):
            return 1 if point.bit_count() % 2 else -1

        estimate = exact_error_estimator(3, parity)
        requests = []

        def optimistic(restriction, budget):
            requests.append((restriction.fixed.bit_count(), budget))
            # Lower endpoint of the estimator contract at lambda=2.
            return estimate(restriction, 2 * budget)

        self.assertEqual(estimate(Restriction(), 4), Fraction(3, 8))
        tree = compile_tree(3, parity, optimistic, 4, Fraction(1, 2),
                            slack=2, factor=2, exact=True)
        self.assertIn((2, 1), requests)
        self.assertEqual([tree(x) for x in range(8)], [parity(x) for x in range(8)])
        self.assertEqual(leaf_count(tree), 8)

    def test_tester_adapter_with_unpromised_acceptances(self):
        def target(point):
            return 1 if point >> (1 + (point & 1)) & 1 else -1

        optimum = exact_error_estimator(3, target)
        calls = []
        def tester(restriction, budget, threshold, delta):
            calls.append(delta)
            # Accept even in the allowed gap, at the soundness endpoint.
            return optimum(restriction, 2 * budget) <= 2 * threshold

        tree = compile_from_tester(3, target, tester, 4, Fraction(1, 4),
                                   slack=2, factor=2, exact_labels=True)
        self.assertTrue(calls)
        self.assertLessEqual(sum(calls), Fraction(1, 6))
        self.assertEqual([tree(x) for x in range(8)], [target(x) for x in range(8)])

    def test_all_three_bit_realizable_targets_with_extreme_estimates(self):
        for table in range(256):
            def target(point):
                return 1 if table >> point & 1 else -1

            optimum = exact_error_estimator(3, target)
            size = next(b for b in range(1, 9) if optimum(Restriction(), b) == 0)
            for slack in (Fraction(3, 2), Fraction(3)):
                _, _, gamma = compiler_parameters(size, Fraction(1, 8), slack, 2)
                def estimator(restriction, budget):
                    if (restriction.ones + budget + table) % 2:
                        return optimum(restriction, int(slack * budget))
                    return 2 * optimum(restriction, budget) + gamma

                tree = compile_tree(3, target, estimator, size, Fraction(1, 8),
                                    slack=slack, factor=2, exact=True)
                self.assertLessEqual(sum(tree(x) != target(x) for x in range(8)), 1)

    def test_regularized_value_callback_requires_no_tree_witness(self):
        def target(x):
            return 1 if x.bit_count() % 2 else -1

        optimum = exact_error_estimator(3, target)
        calls = []
        def value(restriction, penalty, delta):
            max_leaves = 1 << (3 - restriction.fixed.bit_count())
            calls.append(delta)
            return min(optimum(restriction, leaves) + penalty * leaves
                       for leaves in range(1, max_leaves + 1))

        tree = compile_from_value(3, target, value, 8, Fraction(1, 4), exact_labels=True)
        self.assertTrue(calls)
        self.assertEqual([tree(x) for x in range(8)], [target(x) for x in range(8)])

    def test_parameter_formulas_and_sampled_compilation(self):
        depth, rounds, accuracy = compiler_parameters(
            3, Fraction(3, 8), slack=Fraction(5, 2), factor=Fraction(3, 2),
        )
        self.assertEqual((depth, rounds), (3, 5))
        self.assertEqual(accuracy, Fraction(3, 8) / (60 * Fraction(3, 2)**5))

        def target(point):
            return 1 if point & 1 else -1

        tree = compile_tree(1, target, exact_error_estimator(1, target), 2, 1,
                            rng=random.Random(197))
        self.assertEqual((tree(0), tree(1)), (-1, 1))
        self.assertEqual(leaf_count(tree), 2)


if __name__ == "__main__":
    unittest.main()
