"""Exhaustive finite checks for the sharp decision-tree correlation bound."""

from functools import cache
import unittest


def frontier_bound_numerators(depth, largest_budget):
    """Return the claimed optimum times 2**depth for each positive budget."""
    cells = 1 << depth
    minimum_cost = [
        (reached + (cells - reached).bit_count(), reached)
        for reached in range(0, cells + 1, 2)
    ]
    return tuple(
        max(reached for cost, reached in minimum_cost if cost <= budget)
        for budget in range(1, largest_budget + 1)
    )


def split_budgets(left, right):
    """Optimize each leaf budget over the two independent child trees."""
    return (0, 0) + tuple(
        max(left[i] + right[budget - i] for i in range(1, budget)
            if i < len(left) and budget - i < len(right))
        for budget in range(2, len(left) + len(right) - 1)
    )


def parity_optima(depth):
    """Maximize the unnormalized parity correlation, indexed by leaf budget."""
    optima = (0, 1)
    for _ in range(depth):
        optima = split_budgets(optima, optima)
    return optima[1:]


def truth_table_optima(labels):
    """Compute attainable correlation by recursively trying every free query."""
    dimension = (len(labels) - 1).bit_length()

    @cache
    def visit(free, points):
        best = [0, abs(sum(labels[x] for x in points))]
        best.extend([0] * (len(points) - 1))
        for axis in range(dimension):
            if free >> axis & 1:
                left = tuple(x for x in points if x >> axis & 1 == 0)
                right = tuple(x for x in points if x >> axis & 1)
                split = split_budgets(
                    visit(free ^ (1 << axis), left),
                    visit(free ^ (1 << axis), right),
                )
                for budget, score in enumerate(split[2:], start=2):
                    best[budget] = max(best[budget], score)

        for budget in range(2, len(best)):
            best[budget] = max(best[budget - 1], best[budget])
        return tuple(best)

    return visit(len(labels) - 1, tuple(range(len(labels))))[1:]


def affine_cosets(dimension):
    points = range(1 << dimension)
    spaces = {frozenset((0,))}
    for direction in points:
        spaces |= {
            space | frozenset(x ^ direction for x in space) for space in spaces
        }
    return {
        frozenset(x ^ offset for x in space) for offset in points for space in spaces
    }


def fourier_support(labels):
    return frozenset(
        mask for mask in range(len(labels))
        if sum(label * (-1) ** ((x & mask).bit_count() % 2)
               for x, label in enumerate(labels))
    )


class FrontierTest(unittest.TestCase):
    def test_all_parity_budgets_through_ten_bits(self):
        for depth in range(1, 11):
            with self.subTest(depth=depth):
                self.assertEqual(
                    parity_optima(depth),
                    frontier_bound_numerators(depth, 1 << depth),
                )

    def test_all_equivariant_completions_through_three_bits(self):
        for dimension in range(1, 4):
            size = 1 << dimension
            # Overall sign does not affect the optimum. Fix the sign at zero.
            tables = [
                (1,) + tuple(1 - 2 * (mask >> bit & 1) for bit in range(size - 1))
                for mask in range(1 << (size - 1))
            ]
            supports_and_optima = [
                (fourier_support(labels), truth_table_optima(labels))
                for labels in tables
            ]
            for coset in affine_cosets(dimension):
                if 0 in coset:
                    continue
                depth = min(mask.bit_count() for mask in coset)
                realized = [
                    optimum for support, optimum in supports_and_optima
                    if support <= coset
                ]
                with self.subTest(dimension=dimension, coset=coset):
                    self.assertTrue(realized)
                    self.assertEqual(
                        tuple(max(scores) for scores in zip(*realized)),
                        tuple(score << (dimension - depth) for score in
                              frontier_bound_numerators(depth, size)),
                    )


if __name__ == "__main__":
    unittest.main()
