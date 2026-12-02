"""Run exact finite checks with python3 -m unittest -v deferred_greedy."""

from functools import cache
from itertools import product
import unittest


class GatedParity:
    """A chain of OR-gated parity blocks with a final fallback bit."""

    def __init__(self, layers, width):
        self.layers = layers
        self.width = width
        self.gates = [(1 << (j * (width + 2)), 1 << (j * (width + 2) + 1))
                      for j in range(layers)]
        self.parity_bits = [
            tuple(1 << (j * (width + 2) + 2 + i) for i in range(width))
            for j in range(layers)
        ]
        self.fallback = 1 << (layers * (width + 2))
        self.bits = tuple(1 << i for i in range(self.fallback.bit_length()))
        self.gate_mask = sum(sum(pair) for pair in self.gates)
        self.table = tuple(self.evaluate(x) for x in range(2 * self.fallback))

    def evaluate(self, point):
        for gates, parity_bits in zip(self.gates, self.parity_bits):
            if point & sum(gates):
                return (point & sum(parity_bits)).bit_count() & 1
        return int(bool(point & self.fallback))

    def influence_counts(self, fixed, assignment):
        """All unnormalized influences, counted over the full restricted cube."""
        free = (len(self.table) - 1) ^ fixed
        remaining = free
        points = [assignment]
        while remaining:
            points.append(assignment | remaining)
            remaining = (remaining - 1) & free
        return {
            bit: sum(self.table[x] != self.table[x ^ bit] for x in points)
            for bit in self.bits if not fixed & bit
        }

    def fallback_restrictions(self):
        """Every restriction consistent with all gate values being zero."""
        options = ((-1, 0) if bit & self.gate_mask else (-1, 0, 1)
                   for bit in self.bits)
        for values in product(*options):
            fixed = sum(bit for bit, value in zip(self.bits, values) if value >= 0)
            assignment = sum(bit for bit, value in zip(self.bits, values) if value == 1)
            yield fixed, assignment

    def minimum_exact_fallback_leaves(self, cutoff):
        """Minimize the exact tree's leaves intersecting the zero-gate event.

        Allow all positive-influence queries tied with or above the cutoff.
        Subtrees disjoint from the event contribute zero to the objective.
        They can always be completed to an exact tree by top-ranked queries.
        """
        @cache
        def visit(fixed, assignment):
            counts = self.influence_counts(fixed, assignment)
            positive = sorted((count for count in counts.values() if count), reverse=True)
            if not positive:
                return 1
            minimum = positive[min(cutoff, len(positive)) - 1]
            costs = []
            for bit, count in counts.items():
                if count >= minimum:
                    cost = visit(fixed | bit, assignment)
                    if not self.gate_mask & bit:
                        cost += visit(fixed | bit, assignment | bit)
                    costs.append(cost)
            return min(costs)

        return visit(0, 0)


def tribes_value(point, width, count):
    """Evaluate the OR of count disjoint width-bit conjunctions."""
    full_tribe = (1 << width) - 1
    return any((point >> (index * width)) & full_tribe == full_tribe
               for index in range(count))


def matching_points(dimension, restrictions):
    """Enumerate a restricted cube using -1 for free coordinates."""
    fixed = sum(1 << i for i, value in enumerate(restrictions) if value != -1)
    ones = sum(1 << i for i, value in enumerate(restrictions) if value == 1)
    return [point for point in range(1 << dimension) if point & fixed == ones]


class RareGateTests(unittest.TestCase):
    def test_four_tribe_gate(self):
        for width in (2, 3):
            size = 1 << (4 * width)
            table = [tribes_value(point, width, 4) for point in range(size)]
            activation_count = sum(table)
            # p > 2u and every gate pivot has probability at most 2u.
            self.assertEqual(activation_count, size - ((1 << width) - 1)**4)
            self.assertGreater(activation_count << width, 2 * size)
            for bit in (1 << i for i in range(4 * width)):
                pivots = sum(table[x] != table[x ^ bit] for x in range(size))
                self.assertEqual(pivots, 2 * ((1 << width) - 1)**3)
                self.assertLessEqual(pivots << width, 2 * size)
                self.assertGreater(activation_count, pivots)

    def test_fresh_fallback_tribe_under_partial_restrictions(self):
        comparisons = 0
        for width in (2, 3):
            for other_tribes in (1, 2):
                count = 1 + other_tribes
                dimension = width * count
                table = [tribes_value(x, width, count) for x in range(1 << dimension)]
                for restriction in product((-1, 0, 1), repeat=width * other_tribes):
                    points = matching_points(dimension, (-1,) * width + restriction)
                    inactive_other_count = sum(
                        not table[x]
                        for x in points if x & ((1 << width) - 1) == 0
                    )
                    for bit in (1 << i for i in range(width)):
                        pivots = sum(table[x] != table[x ^ bit] for x in points)
                        self.assertEqual(pivots, 2 * inactive_other_count)
                        self.assertLessEqual(pivots << width, 2 * len(points))
                        comparisons += 1
        print(f"Exact fresh-tribe influence comparisons: {comparisons}")

    def test_composed_block_defers_gate_and_fresh_fallback_bits(self):
        # Eight gate bits, two parity bits, and two fallback tribes.
        table = [
            ((point >> 8) & 0b11).bit_count() & 1
            if tribes_value(point, 2, 4)
            else tribes_value(point >> 10, 2, 2)
            for point in range(1 << 14)
        ]
        for fixed_parity, *other_tribe in product((-1, 0, 1), repeat=3):
            points = matching_points(
                14, (-1,) * 8 + (fixed_parity, -1, -1, -1) + tuple(other_tribe),
            )
            parity_count = sum(table[x] != table[x ^ (1 << 9)] for x in points)
            for index in (*range(8), 10, 11):
                competing_count = sum(table[x] != table[x ^ (1 << index)] for x in points)
                self.assertGreater(parity_count, competing_count)

    def test_fallback_can_keep_fresh_tribe_after_prefix(self):
        width = 2
        fresh_points = matching_points(4, (0, -1, -1, -1))
        # The first tribe was disabled by the prefix. The fresh tribe still
        # attains both values, with the unchanged activation probability.
        fresh_labels = [tribes_value(x, width, 2) for x in fresh_points]
        self.assertEqual(sum(fresh_labels) << width, len(fresh_points))
        # A terminal bit has no residual variation after it has been queried.
        self.assertEqual({x & 1 for x in matching_points(1, (0,))}, {0})
        self.assertEqual({x & 1 for x in matching_points(1, (1,))}, {1})


class DeferredGreedyTests(unittest.TestCase):
    def test_exact_influences(self):
        compared = 0
        for layers, width in ((1, 1), (1, 2), (1, 3), (2, 1), (2, 2)):
            function = GatedParity(layers, width)
            for fixed, assignment in function.fallback_restrictions():
                counts = function.influence_counts(fixed, assignment)
                for gates, parity_bits in zip(function.gates, function.parity_bits):
                    if fixed & sum(gates):
                        continue
                    for bit in parity_bits:
                        if fixed & bit:
                            continue
                        for competing_bit in (*gates, function.fallback):
                            if not fixed & competing_bit:
                                self.assertGreater(
                                    counts[bit], counts[competing_bit],
                                    (layers, width, fixed, assignment, bit, competing_bit),
                                )
                                compared += 1
        self.assertGreater(compared, 0)
        print(f"Exact strict influence comparisons: {compared}")

    def test_exact_top_cutoff_fallback_leaf_minima(self):
        cases = {
            (1, 1, 1): 4,
            (1, 2, 1): 8,
            (1, 2, 2): 4,
            (2, 1, 1): 8,
            (2, 2, 1): 32,
            (2, 2, 2): 8,
        }
        for (layers, width, cutoff), expected in cases.items():
            with self.subTest(layers=layers, width=width, cutoff=cutoff):
                function = GatedParity(layers, width)
                self.assertEqual(function.minimum_exact_fallback_leaves(cutoff), expected)


if __name__ == "__main__":
    unittest.main()
