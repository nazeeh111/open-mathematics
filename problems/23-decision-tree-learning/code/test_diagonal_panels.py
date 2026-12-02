"""Run with python3 -m unittest -v test_diagonal_panels from this directory."""

from functools import cache
from itertools import combinations, product
import unittest
import random
from fractions import Fraction

from diagonal_panels import acquire, ceil_log2, panel_point


def address_value(point, depth):
    address = point & ((1 << depth) - 1)
    return point >> (depth + address) & 1


def optimum_mistakes(examples, width, max_leaves):
    """Exact minimum mistakes at every available leaf budget."""
    @cache
    def visit(rows, free, budget):
        positives = sum(label for _, label in rows)
        best = min(positives, len(rows) - positives)
        if budget <= 1 or best == 0:
            return best
        for bit in range(width):
            if not free >> bit & 1:
                continue
            left = tuple(row for row in rows if not row[0] >> bit & 1)
            right = tuple(row for row in rows if row[0] >> bit & 1)
            if left and right:
                remaining = free ^ (1 << bit)
                for left_budget in range(1, budget):
                    best = min(best, visit(left, remaining, left_budget)
                               + visit(right, remaining, budget - left_budget))
        return best

    return tuple(visit(tuple(examples), (1 << width) - 1, budget)
                 for budget in range(1, max_leaves + 1))


def canonical_panel_plan(depth, panel):
    """Read distinct address colors, then evaluate the selected data literal."""
    address_colors = sorted({color for color, _ in panel[:depth]})
    plan = {}
    for values in product((0, 1), repeat=len(address_colors)):
        seen = dict(zip(address_colors, values))
        address = sum((seen[color] ^ sign) << i
                      for i, (color, sign) in enumerate(panel[:depth]))
        color, sign = panel[depth + address]
        if color in seen:
            plan[values] = (None, seen[color] ^ sign)
        else:
            plan[values] = (color, sign)
    return address_colors, plan


class DiagonalPanelTests(unittest.TestCase):
    def test_common_table_acquisition(self):
        def target(x):
            return (x >> 2) & 1

        self.assertEqual([ceil_log2(x) for x in (1, 2, Fraction(9, 4), 4)], [0, 1, 2, 2])
        shared = list(acquire(5, 2, 2, Fraction(3, 4), Fraction(1, 8),
                              target, random.Random(12)))
        self.assertTrue(all(table.agrees(target) for table in shared))
        # Exhaust the required width-three projections for this fixed seed.
        for subset in combinations(range(5), 3):
            self.assertTrue(any(len({t.coordinates[i][0] for i in subset}) == 3
                                for t in shared))
        impostor = lambda x: x & 1
        self.assertTrue(any(not table.agrees(impostor) for table in shared))
        identity, = acquire(3, 4, 4, Fraction(1, 8), Fraction(1, 8), target)
        self.assertEqual(identity.coordinates, ((0, 0), (1, 0), (2, 0)))

    def test_unanimous_local_root_can_waste_global_leaves(self):
        def costs(rows, width):
            result = []
            for bit in range(width):
                subtrees = [tuple(row for row in rows if row[0] >> bit & 1 == b)
                            for b in (0, 1)]
                result.append(sum(optimum_mistakes(part, width, len(part)).index(0) + 1
                                  for part in subtrees))
            return result

        target = lambda x: int(x in (0, 3, 4))
        self.assertEqual(costs([(x, target(x)) for x in range(8)], 3), [5, 5, 7])
        for panel in product(tuple(product(range(2), (0, 1))), repeat=3):
            local = [(z, target(panel_point(panel, z))) for z in range(4)]
            root_costs = costs(local, 2)
            self.assertEqual(root_costs[panel[2][0]], min(root_costs[c] for c, _ in panel))

    def test_all_shallow_restrictions(self):
        checked = 0
        for depth in range(1, 3):
            data_count = 1 << depth
            width = depth + data_count
            for count in range(depth + 1):
                for fixed_bits in combinations(range(width), count):
                    mask = sum(1 << bit for bit in fixed_bits)
                    free_address = depth - sum(bit < depth for bit in fixed_bits)
                    reachable = 1 << free_address
                    for fixed_values in product((0, 1), repeat=count):
                        fixed = sum(value << bit for bit, value in zip(fixed_bits, fixed_values))
                        labels = [
                            address_value(point, depth) for point in range(1 << width)
                            if point & mask == fixed
                        ]
                        mistakes = min(sum(labels), len(labels) - sum(labels))
                        self.assertGreaterEqual(
                            mistakes * 2 * reachable,
                            (reachable - free_address) * len(labels),
                        )
                        self.assertGreaterEqual(4 * mistakes, len(labels))
                        checked += 1
        print(f"Exact shallow restrictions: {checked}")

    def test_all_signed_address_panels(self):
        checked = 0
        for depth, colors in product((1, 2), (1, 2, 3)):
            data_count = 1 << depth
            coordinates = tuple(product(range(colors), (0, 1)))

            @cache
            def optimal_size(labels):
                examples = tuple(enumerate(labels))
                return optimum_mistakes(examples, colors, 1 << colors).index(0) + 1

            for panel in product(coordinates, repeat=depth + data_count):
                address_colors, plan = canonical_panel_plan(depth, panel)
                leaves = sum(1 if color is None else 2 for color, _ in plan.values())
                self.assertLessEqual(leaves, 2 ** (len(address_colors) + 1))
                if len(address_colors) == depth:
                    hits = sum(color in address_colors for color, _ in panel[depth:])
                    self.assertEqual(leaves, 2 * data_count - hits)
                labels = []
                for latent in range(1 << colors):
                    seen = tuple(latent >> color & 1 for color in address_colors)
                    color, sign = plan[seen]
                    prediction = sign if color is None else sign ^ (latent >> color & 1)
                    truth = address_value(panel_point(panel, latent), depth)
                    self.assertEqual(prediction, truth)
                    labels.append(truth)
                self.assertLessEqual(optimal_size(tuple(labels)), leaves)
                checked += 1
        print(f"Exhaustively checked signed diagonal panels: {checked}")

    def test_injective_colorings_realize_every_signed_assignment(self):
        # Three original coordinates and three latent bits. Every injective
        # coloring on a fixed coordinate set gives a uniform projected chart.
        for colors in product(range(3), repeat=3):
            for signs in product((0, 1), repeat=3):
                panel = tuple(zip(colors, signs))
                for size in (1, 2, 3):
                    for selected in combinations(range(3), size):
                        if len({colors[i] for i in selected}) != size:
                            continue
                        points = [panel_point(panel, latent) for latent in range(8)]
                        for assignment in product((0, 1), repeat=size):
                            matches = sum(
                                tuple(point >> i & 1 for i in selected) == assignment
                                for point in points
                            )
                            self.assertEqual(matches, 1 << (3 - size))

    def test_per_panel_stumps_cannot_be_shared(self):
        pooled = []
        for signs in product((0, 1), repeat=2):
            panel = ((0, 0), (0, signs[0]), (0, signs[1]))
            points = tuple(panel_point(panel, latent) for latent in (0, 1))
            examples = tuple((point, address_value(point, 1)) for point in points)
            self.assertEqual(optimum_mistakes(examples, 3, 2)[-1], 0)
            pooled.extend(examples)
        self.assertEqual(sorted(point for point, _ in pooled), list(range(8)))
        self.assertEqual(optimum_mistakes(pooled, 3, 4), (4, 2, 2, 0))


if __name__ == "__main__":
    unittest.main()
