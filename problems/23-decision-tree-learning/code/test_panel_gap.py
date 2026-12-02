"""Finite exact checks for XOR addressing under signed identifications."""

from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import prod
import unittest

from diagonal_panels import panel_point


def addressing(point, depth):
    address = point & ((1 << depth) - 1)
    return point >> (depth + address) & 1


def restrictions(width, max_fixed):
    for count in range(max_fixed + 1):
        for coordinates in combinations(range(width), count):
            mask = sum(1 << axis for axis in coordinates)
            for values in product((0, 1), repeat=count):
                fixed = sum(value << axis for axis, value in zip(coordinates, values))
                yield mask, fixed


def sign_bias(labels):
    return Fraction(len(labels) - 2 * sum(labels), len(labels))


@cache
def optimum_leaves(labels):
    """Exact size across all ordinary single-bit decision trees."""
    if all(label == labels[0] for label in labels):
        return 1
    sizes = []
    for axis in range((len(labels) - 1).bit_length()):
        zero = tuple(label for point, label in enumerate(labels) if not point >> axis & 1)
        one = tuple(label for point, label in enumerate(labels) if point >> axis & 1)
        if zero != one:
            sizes.append(optimum_leaves(zero) + optimum_leaves(one))
    return min(sizes)


def projected_table(panels, depth, colors):
    return tuple(
        sum(addressing(panel_point(panel, point), depth) for panel in panels) & 1
        for point in range(1 << colors)
    )


def distinct_color_bound(panels, depth):
    return sum(
        1 << len({panel[depth + address][0] for panel, address in zip(panels, addresses)})
        for addresses in product(range(1 << depth), repeat=len(panels))
    )


def sibling_bound(panels, depth, orders):
    addresses = 1 << depth
    size = 1
    for panel, order in zip(panels, orders):
        last_bit = 1 << order[-1]
        matches = sum(
            panel[depth + address] == panel[depth + (address | last_bit)]
            for address in range(addresses)
            if not address & last_bit
        )
        size *= 2 * addresses - 2 * matches
    return size


class PanelGapTests(unittest.TestCase):
    def test_all_one_gadget_shallow_biases_through_depth_three(self):
        for depth in range(1, 4):
            addresses = 1 << depth
            address_mask = addresses - 1
            width = depth + addresses
            table = tuple(addressing(point, depth) for point in range(1 << width))
            maximum = Fraction(0)
            for fixed_mask, fixed in restrictions(width, depth):
                labels = tuple(label for point, label in enumerate(table)
                               if point & fixed_mask == fixed)
                address_fixed = fixed_mask & address_mask
                reachable = addresses >> address_fixed.bit_count()
                compatible_fixed_data = sum(
                    address & address_fixed == fixed & address_mask
                    and bool(fixed_mask >> (depth + address) & 1)
                    for address in range(addresses)
                )
                bias = abs(sign_bias(labels))
                self.assertLessEqual(bias, Fraction(compatible_fixed_data, reachable))
                maximum = max(maximum, bias)
            self.assertEqual(maximum, Fraction(1, 2))

    def test_conditional_xor_shallow_error(self):
        depth, copies = 1, 3
        width = depth + (1 << depth)
        local = {}
        for fixed_mask, fixed in restrictions(width, width):
            local[fixed_mask, fixed] = tuple(
                addressing(point, depth) for point in range(1 << width)
                if point & fixed_mask == fixed
            )

        for cubes in product(local, repeat=copies):
            counts = tuple(mask.bit_count() for mask, _ in cubes)
            if sum(counts) >= copies * (depth + 1):
                continue
            factors = tuple(local[cube] for cube in cubes)
            xor = tuple(sum(labels) & 1 for labels in product(*factors))
            bias = sign_bias(xor)
            self.assertEqual(bias, prod(map(sign_bias, factors)))
            best_constant_error = (1 - abs(bias)) / 2
            shallow_factors = sum(count <= depth for count in counts)
            self.assertGreaterEqual(best_constant_error,
                                    (1 - Fraction(1, 1 << shallow_factors)) / 2)
            self.assertGreaterEqual(best_constant_error, Fraction(1, 4))

    def test_projected_tree_size_for_all_pairs_of_small_signed_panels(self):
        coordinates = tuple(product(range(2), (0, 1)))
        all_panels = tuple(product(coordinates, repeat=3))
        for panels in product(all_panels, repeat=2):
            optimum = optimum_leaves(projected_table(panels, 1, 2))
            self.assertLessEqual(optimum, distinct_color_bound(panels, 1))
            self.assertLessEqual(optimum, sibling_bound(panels, 1, ((0,), (0,))))

    def test_projected_tree_size_under_fixed_address_permutations(self):
        first = ((0, 1), (1, 0), (3, 0), (3, 1), (3, 0), (3, 1))
        second = ((2, 1), (0, 0), (3, 1), (4, 1), (3, 1), (4, 0))
        third = ((0, 0), (0, 1), (1, 1), (4, 0), (4, 0), (1, 0))
        panels = (first, second, third)
        optimum = optimum_leaves(projected_table(panels, 2, 5))
        self.assertLessEqual(optimum, distinct_color_bound(panels, 2))
        sibling_bounds = tuple(
            sibling_bound(panels, 2, orders)
            for orders in product(tuple(permutations(range(2))), repeat=len(panels))
        )
        self.assertLessEqual(optimum, min(sibling_bounds))
        self.assertLess(min(sibling_bounds), max(sibling_bounds))
        self.assertEqual(sibling_bound((first,), 2, ((0, 1),)), 4)
        self.assertEqual(sibling_bound((first,), 2, ((1, 0),)), 8)

    def test_repeat_expectation_for_independent_nonuniform_color_laws(self):
        colors = range(3)
        laws = tuple(tuple(Fraction(weight, 6) for weight in row) for row in (
            (6, 0, 0), (0, 3, 3), (1, 2, 3), (4, 1, 1), (2, 2, 2)
        ))
        for copies in range(1, 5):
            choices = tuple(product(colors, repeat=copies))
            for rows in product(laws, repeat=copies):
                lam = tuple(sum(row[color] for row in rows) for color in colors)
                internal = sum(probability**2 for row in rows for probability in row)
                expected = sum(
                    (copies - len(set(selected)))
                    * prod(row[color] for row, color in zip(rows, selected))
                    for selected in choices
                )
                occupancy = sum(
                    lam[color] - 1 + prod(1 - row[color] for row in rows)
                    for color in colors
                )
                self.assertEqual(expected, occupancy)
                detailed = (sum(value**2 / (1 + value) for value in lam) - internal) / 2
                simplified = (Fraction(copies**2, len(colors) + copies) - internal) / 2
                self.assertGreaterEqual(expected, detailed)
                self.assertGreaterEqual(detailed, simplified)


if __name__ == "__main__":
    unittest.main()
