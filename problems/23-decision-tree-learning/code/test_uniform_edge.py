"""Exact small-instance checks for the edge-encoding bounds."""
from fractions import Fraction
from functools import cache
from itertools import combinations, product
import unittest


def restrictions(n):
    for pattern in product((-1, 0, 1), repeat=n):
        fixed = sum(1 << i for i, value in enumerate(pattern) if value >= 0)
        bits = sum(1 << i for i, value in enumerate(pattern) if value == 1)
        yield fixed, bits


def optimal_leaves(table):
    @cache
    def solve(values):
        if len(set(values)) == 1:
            return 1
        n = len(values).bit_length() - 1
        return min(sum(solve(tuple(y for x, y in enumerate(values) if x >> i & 1 == b))
                       for b in (0, 1)) for i in range(n))
    return solve(tuple(table))


class UniformEdgeTests(unittest.TestCase):
    def test_disjoint_and_flags(self):
        for n, w in ((3, 1), (3, 2), (4, 1)):
            vertices = (1 << w) - 1
            edges = list(combinations(range(n), 2))
            for graph in range(1, 1 << len(edges)):
                accepted = {sum(1 << i for i in pair)
                            for j, pair in enumerate(edges) if graph >> j & 1}
                table = []
                for x in range(1 << (n*w)):
                    flags = sum(1 << i for i in range(n)
                                if (x >> (i*w)) & vertices == vertices)
                    table.append(flags in accepted)
                q = Fraction(1, 2**w)
                mass = Fraction(sum(table), len(table))
                self.assertEqual(mass, len(accepted) * q**2 * (1-q)**(n-2))
                for mask, bits in restrictions(n*w):
                    if all(y for x, y in enumerate(table) if x & mask == bits):
                        self.assertGreaterEqual(mask.bit_count(), n-2+2*w)

    def test_overlapping_flags(self):
        # Five singleton supports form a packing. The sixth flag shares them.
        predicate = [(x.bit_count() + (x.bit_count() % 2)) == 2 for x in range(32)]
        self.assertTrue(any(predicate))
        for mask, bits in restrictions(5):
            if all(y for x,y in enumerate(predicate) if x & mask == bits):
                self.assertGreaterEqual(mask.bit_count(), 3)

    def test_relative_error_bound_shallow_cells(self):
        # Two copies, three disjoint two-bit AND flags per copy, one edge.
        n, d, q = 3, 2, Fraction(1, 4)
        alpha = (1 + abs(1 - 2*q)**(n-d)) / 2
        def base(x):
            flags = sum(1 << i for i in range(n) if (x >> (2*i)) & 3 == 3)
            return flags == 3
        values = [base(x) ^ base(x >> 6) for x in range(1 << 12)]
        self.assertTrue(any(values))
        for mask in (0, *(1 << i for i in range(12))):
            for bits in {0, mask}:
                on_cell = [y for x,y in enumerate(values) if x & mask == bits]
                self.assertLessEqual(Fraction(sum(on_cell), len(on_cell)), alpha)

    def test_independent_xor_optima(self):
        for a, b in product((0, 1, 2, 3), repeat=2):
            # On two flags the single edge is encoded by 11. Translate
            # each pair independently so the positive point can be any word.
            table = [((x & 3) == a) ^ ((x >> 2) == b) for x in range(16)]
            opt = optimal_leaves(table)
            bound = (1 + Fraction(3, 4)) ** 2
            self.assertGreaterEqual(opt, bound)
            self.assertEqual(Fraction(sum(table), 16), Fraction(3, 8))
            self.assertLessEqual(Fraction(sum(table), 16), Fraction(opt-1, 3))


if __name__ == '__main__':
    unittest.main()
