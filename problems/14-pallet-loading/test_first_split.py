"""Regression checks for the indexed two-band split (Python 3.10+)."""

from dataclasses import replace
from itertools import product
from unittest import TestCase
from unittest.mock import patch

from cyclic import Grid, verify_grids

from first_split import Plan, bounds, verify


def board(p):
    return ((p.H, p.W) if p.transpose else (p.W, p.H)) + (p.a, p.b)


def flat(p):
    return [grid for i in range(p.boxes) for grid in p.box_at(i).grids]


class SplitTests(TestCase):
    def test_exact_examples(self):
        for W, H, a, b, n, boxes in [
            (43, 26, 3, 7, 53, 8),
            (61, 35, 3, 10, 71, 8),
            (337, 62, 5, 16, 261, 16),
            (417, 62, 5, 16, 323, 16),
            (1277, 114, 7, 29, 717, 24),
        ]:
            for swapped, rotated, g in product((False, True), (False, True), (1, 11)):
                walls = (g * W + g // 3, g * H + g // 2)
                tiles = (g * a, g * b)
                args = (walls[::-1] if swapped else walls) + (
                    tiles[::-1] if rotated else tiles
                )
                value, p = bounds(*args)
                self.assertEqual((value, p.boxes), (n, boxes))
                self.assertTrue(verify(*args, n, p))
                self.assertFalse(verify(*args, n + 1, p))
                self.assertFalse(verify(*args, n, replace(p, t=p.t + 1)))
                self.assertFalse(verify(*args, n, replace(p, transpose=not swapped)))
                self.assertTrue(verify_grids(*args, n, flat(p)))

    def test_index_agreement(self):
        for p in (Plan(1, 2), Plan(2, 3), Plan(4, 5, 1, True)):
            grids = flat(p)
            self.assertEqual(len(grids), p.grids)
            self.assertEqual(grids, [p.grid_at(i) for i in range(p.grids)])
            index = 0
            for grid in grids:
                for j in range(grid.rows):
                    for i in range(grid.columns):
                        g = Grid(
                            grid.x + i * grid.w,
                            grid.y + j * grid.h,
                            grid.w,
                            grid.h,
                            1,
                            1,
                        )
                        self.assertEqual(p.tile_at(index), g)
                        index += 1
            self.assertEqual(index, p.count)

    def test_interior_stage(self):
        for s in range(3, 17):
            for d in (s + 1, 17 * s + 3):
                p = Plan(s, d, s + 2)
                counts = [sum(b.count for b in p._stage(i)) for i in range(2, s)]
                self.assertEqual(set(counts), {counts[0]})

    def test_interior_index_extremes(self):
        """Check both ends of selected lists using the total area to find the stride."""
        for s in (4, 7, 8, 2**110 + 17, 2**1024 + 1):
            for transpose in (False, True):
                p = Plan(s, 3 * s + 7, 2**83 + 1, transpose)
                first = sum(p.box_at(i).count for i in range(7))
                last = sum(p.box_at(p.boxes - i).count for i in range(1, 10))
                stride, remainder = divmod(p.count - first - last, s - 2)
                self.assertEqual(remainder, 0)
                for i in {2, s // 2, s - 1}:
                    start = 7 + (i - 2) * 8
                    grid = 10 + (i - 2) * 12
                    tile = first + (i - 2) * stride
                    for k in range(8):
                        box = p.box_at(start + k)
                        for g in box.grids:
                            self.assertEqual(g, p.grid_at(grid))
                            self.assertEqual(
                                p.tile_at(tile), Grid(g.x, g.y, g.w, g.h, 1, 1)
                            )
                            tile += g.columns * g.rows
                            far = Grid(
                                g.x + (g.columns - 1) * g.w,
                                g.y + (g.rows - 1) * g.h,
                                g.w,
                                g.h,
                                1,
                                1,
                            )
                            self.assertEqual(p.tile_at(tile - 1), far)
                            grid += 1
                    self.assertEqual(grid, 10 + (i - 1) * 12)
                    self.assertEqual(tile, first + (i - 1) * stride)

    def test_outside_family(self):
        for args in [
            (22, 26, 3, 7),
            (257, 62, 5, 16),
            (337, 61, 5, 16),
            (337, 62, 5, 15),
            (100, 61, 7, 16),
            (100, 100, 1, 1),
            (44, 26, 3, 7),
            (337, 62, 5, 6),
            (200, 200, 4, 11),
        ]:
            self.assertEqual(bounds(*args), (None, None))
            self.assertFalse(verify(*args, 1, Plan(1, 2)))

    def test_invalid(self):
        for args in [(0, 1), (False, 2), (1, 2.5), (2, 2), (2, 3, -1), (1, 2, 0, 0)]:
            with self.assertRaises(ValueError):
                Plan(*args)
        p = Plan(1, 2)
        for func, end in [
            (p.box_at, p.boxes),
            (p.grid_at, p.grids),
            (p.tile_at, p.count),
        ]:
            for i in (-1, end, True, 0.0):
                with self.assertRaises(IndexError):
                    func(i)
        with self.assertRaises(ValueError):
            verify(*board(p), 0, p)

    def test_no_expansion_for_huge_parameters(self):
        s = 1 << 1024
        p = Plan(s, 3 * s + 1, (1 << 514) + 13, True)
        args = board(p)
        with patch.object(Plan, "_piece", side_effect=AssertionError("expansion")):
            self.assertTrue(verify(*args, p.count, p))
            self.assertFalse(verify(*args, p.count + 1, p))
        for k in (0, p.boxes // 2, p.boxes - 1):
            self.assertGreater(p.box_at(k).count, 0)
        for k in (0, p.grids // 2, p.grids - 1):
            self.assertGreater(p.grid_at(k).columns, 0)
        for k in (0, p.count // 2, p.count - 1):
            self.assertTrue(verify_grids(*args, 1, [p.tile_at(k)]))

    def test_eight_box_sequence_pairs(self):
        """Check the displayed quotient even with exponentially large widths."""
        for d in (2, 3, 4, 7, 1000, 1 << 150):
            p = Plan(1, d)
            boxes = {name: p.box_at(i) for i, name in enumerate("CABEDFGH")}
            self.assertEqual(p.count, 18 * d + 17)
            self.assertEqual(sum(c.count for c in boxes.values()), p.count)
            S = "ABCEGFDH"
            T = "CDBFEAHG"
            for i, name in enumerate(S):
                x = max(
                    (
                        boxes[j].x + boxes[j].w
                        for j in S[:i]
                        if T.index(j) < T.index(name)
                    ),
                    default=0,
                )
                y = max(
                    (
                        boxes[j].y + boxes[j].h
                        for j in S[:i]
                        if T.index(j) > T.index(name)
                    ),
                    default=0,
                )
                self.assertEqual((x, y), (boxes[name].x, boxes[name].y))
            self.assertTrue(verify_grids(*board(p), p.count, flat(p)))

    def test_expanded_permutation(self):
        """Read all 53 tile labels and verify both wall-weight pairs."""
        p = Plan(1, 2)
        boxes = {name: p.box_at(i) for i, name in enumerate("CABEDFGH")}
        order = []
        for second, letters in enumerate(("ABCEGFDH", "CDBFEAHG")):
            labels = []
            for name in letters:
                c = boxes[name]
                ids = ((0, 3, 2, 1), (2, 0, 1, 3))[second] if name == "E" else (0,)
                for j in ids:
                    g = c.grids[j]
                    rows = range(g.rows - 1, -1, -1) if second else range(g.rows)
                    for r in rows:
                        for col in range(g.columns):
                            labels.append((name, j, col, r))
            self.assertEqual(len(set(labels)), p.count)
            order.append(labels)
        ranks = [order[1].index(label) for label in order[0]]
        for a, b, W, H in ((3, 7, 43, 26), (7, 16, 100, 60)):
            x, y, output = [], [], []
            for i, (name, j, _, _) in enumerate(order[0]):
                w, h = (a, b) if boxes[name].grids[j].w == 3 else (b, a)
                l = max((x[z] for z in range(i) if ranks[z] < ranks[i]), default=0)
                low = max((y[z] for z in range(i) if ranks[z] > ranks[i]), default=0)
                x.append(l + w)
                y.append(low + h)
                output.append(Grid(l, low, w, h, 1, 1))
            self.assertEqual((max(x), max(y)), (W, H))
            self.assertTrue(verify_grids(W, H, a, b, p.count, output))
            self.assertFalse(verify_grids(W - 1, H, a, b, p.count, output))
        # Minimum number of proper consecutive intervals of positions
        # with consecutive values, using the shortest partition of each prefix.
        best = [0]
        for j in range(1, len(ranks) + 1):
            best.append(
                1
                + min(
                    best[i]
                    for i in range(j)
                    if (i > 0 or j < len(ranks))
                    and max(ranks[i:j]) - min(ranks[i:j]) == j - i - 1
                )
            )
        self.assertEqual(best[-1], 8)

    def test_repeated_return_bounds(self):
        for s in range(1, 16):
            for d in (s + 1, 2 * (s + 1) - 1, 2 * (s + 1), 4 * s + 7):
                p = Plan(s, d)
                self.assertEqual(p.boxes, 8 * s)
                self.assertEqual(p.grids, 12 * s - 1)
                self.assertTrue(verify_grids(*board(p), p.count, flat(p)))
