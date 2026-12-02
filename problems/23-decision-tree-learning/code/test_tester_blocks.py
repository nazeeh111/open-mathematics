import unittest
from fractions import Fraction
from functools import cache

from overlap import Leaf, Split
from tester_blocks import build_dt


def _callbacks(labels):
    dimension = (len(labels) - 1).bit_length()

    @cache
    def leaf_error(mask, point):
        selected = [label for x, label in enumerate(labels) if x & mask == point]
        positives = sum(selected)
        label = int(2 * positives > len(selected))
        return label, Fraction(min(positives, len(selected) - positives), len(selected))

    @cache
    def optimum(mask, point, budget):
        result = leaf_error(mask, point)[1]
        for position in range(dimension):
            bit = 1 << position
            if not mask & bit:
                for left_budget in range(1, budget):
                    left = optimum(mask | bit, point, left_budget)
                    right = optimum(mask | bit, point | bit, budget - left_budget)
                    result = min(result, (left + right) / 2)
        return result

    return leaf_error, optimum


class TesterBlockTests(unittest.TestCase):
    def test_all_small_exact_estimator_targets(self):
        for truth_table in range(256):
            labels = [(truth_table >> point) & 1 for point in range(8)]
            leaf_error, optimum = _callbacks(labels)
            for budget in (1, 2, 4):
                tree = build_dt(3, budget, 2, 2, 1, leaf_error, optimum)
                mistakes = sum(tree(point) != label for point, label in enumerate(labels))
                with self.subTest(truth_table=truth_table, budget=budget):
                    self.assertEqual(Fraction(mistakes, 8), optimum(0, 0, budget))

    def test_size_slack_expands_open_frontier(self):
        labels = [point.bit_count() % 2 for point in range(4)]
        leaf_error, optimum = _callbacks(labels)

        def estimate(mask, point, budget):
            # Opt_(2t) itself satisfies both tester inequalities for C=1, gamma=0.
            return optimum(mask, point, 2 * budget)

        tree = build_dt(2, 2, 1, 2, 2, leaf_error, estimate)
        self.assertIsInstance(tree, Split)
        self.assertIsInstance(tree.zero, Split)
        self.assertIsInstance(tree.one, Split)
        self.assertEqual([tree(point) for point in range(4)], labels)
        self.assertEqual(optimum(0, 0, 2), Fraction(1, 2))

    def test_block_limit_and_preferred_constant_stop(self):
        labels = [0, 1, 1, 0]
        leaf_error, optimum = _callbacks(labels)
        self.assertEqual(build_dt(2, 4, 1, 0, 1, leaf_error, optimum), Leaf(0))
        self.assertEqual(build_dt(2, 2, 1, 2, 1, leaf_error, optimum), Leaf(0))


if __name__ == "__main__":
    unittest.main()
