"""Exact finite checks for grouped-address parity and signed panels."""

from itertools import combinations, product
from fractions import Fraction
from math import comb
import unittest


class GroupedAddressTests(unittest.TestCase):
    def test_all_shallow_restrictions_on_four_groups_of_two(self):
        address_width = group_width = 2
        groups = ((2, 8), (7, 4), (5, 3), (9, 6))
        width = address_width + sum(map(len, groups))
        parity_masks = tuple(sum(1 << bit for bit in group) for group in groups)
        labels = [
            (point & parity_masks[point & 3]).bit_count() % 2
            for point in range(1 << width)
        ]
        for depth in range(address_width + group_width):
            for fixed in combinations(range(width), depth):
                fixed_mask = sum(1 << bit for bit in fixed)
                positive = [0] * (1 << width)
                for point, label in enumerate(labels):
                    positive[point & fixed_mask] += label

                completions = 1 << (width - depth)
                for assignment in product((0, 1), repeat=depth):
                    fixed_value = sum(value << bit for bit, value in zip(fixed, assignment))
                    ones = positive[fixed_value]
                    self.assertGreaterEqual(4 * min(ones, completions - ones), completions)

    def test_all_signed_groups_of_six_literals_on_two_colors(self):
        group_width = 6
        colors = range(2)
        literal_types = tuple(product(colors, (0, 1)))
        for group in product(literal_types, repeat=group_width):
            counts = [sum(color == c for color, _ in group) for c in colors]
            disjoint_pairs = sum(count // 2 for count in counts)
            odd_colors = [color for color in colors if counts[color] % 2]
            sign = sum(negative for _, negative in group) % 2
            self.assertLessEqual(len(odd_colors), group_width - 2 * disjoint_pairs)

            values = [
                sum(((point >> color) & 1) ^ negative for color, negative in group) % 2
                for point in range(1 << len(colors))
            ]
            self.assertEqual(values, [
                (sign + sum((point >> color) & 1 for color in odd_colors)) % 2
                for point in range(1 << len(colors))
            ])
            relevant = {
                color for color in colors
                if any(label != values[point ^ (1 << color)]
                       for point, label in enumerate(values))
            }
            self.assertEqual(relevant, set(odd_colors))

    def test_without_replacement_birthday_bound_for_small_histograms(self):
        # Exhaust all four-color histograms with two to ten positions.
        # Keep draws with a positive union-bound denominator. Check the
        # stronger finite product preceding the exponential estimate:
        # P(no color collision) <= product(1-i/m) / (1-binomial(t,2)/R).
        color_count = 4
        for counts in product(range(11), repeat=color_count):
            population = sum(counts)
            if not 2 <= population <= 10:
                continue
            colors = tuple(color for color, count in enumerate(counts) for _ in range(count))
            for draws in range(2, min(population, color_count + 1) + 1):
                if comb(draws, 2) >= population:
                    continue
                clean = sum(
                    len({colors[position] for position in positions}) == draws
                    for positions in combinations(range(population), draws)
                )
                probability = Fraction(clean, comb(population, draws))
                distinct_iid_bound = Fraction(1)
                for index in range(draws):
                    distinct_iid_bound *= Fraction(max(0, color_count - index), color_count)
                distinct_indices_bound = 1 - Fraction(comb(draws, 2), population)
                self.assertLessEqual(probability, distinct_iid_bound / distinct_indices_bound)


if __name__ == "__main__":
    unittest.main()
