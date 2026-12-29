"""Geometry and large-index checks for the one-advance hierarchy."""

from collections import Counter, defaultdict
from dataclasses import replace
from itertools import pairwise, product
from unittest import TestCase
from unittest.mock import patch

from cyclic import Grid, verify_grids

from first_split import Plan
from wide_split import WidePlan, hierarchy, verify_hierarchy


def dimensions(p):
    return (p.H, p.W) if p.transpose else (p.W, p.H)


def flat(p):
    return [p.grid_at(i) for i in range(p.grids)]


def intersections(W, H, items):
    """Sweep rectangles in half-open form. Reconstruct each gap from its two neighbors."""
    xs = defaultdict(list)
    for x, y, r, z in items:
        assert 0 <= x < r <= W and 0 <= y < z <= H
        xs[x].append((1, y, z))
        xs[r].append((-1, y, z))
    active = set()
    prev = 0
    holes = {}
    for x in sorted(xs):
        if x > prev:
            height = 0
            for y, z in sorted(active) + [(H, H)]:
                assert y >= height
                if y > height:
                    assert x - prev == 1 and prev not in holes
                    holes[prev] = (height, y)
                height = z
        for sign, y, z in sorted(xs[x]):
            if sign < 0:
                active.remove((y, z))
            else:
                assert (y, z) not in active
                active.add((y, z))
        prev = x
    assert prev == W and not active
    return holes


def geometry(s, d, t):
    p = WidePlan(s, d, t)
    W, H = dimensions(p)
    a, b = p.a, p.b
    children = [p.box_at(i) for i in range(p.boxes)]
    grids = [g for c in children for g in c.grids]
    assert len(children) == 8 * s - 2 and len(grids) == 12 * s + 1
    assert grids == flat(p)
    assert Counter(len(c.grids) for c in children) == {1: 6 * s - 3, 2: s, 4: s + 1}
    assert sum(c.count for c in children) == W * H // (a * b)
    missing = Counter(c.w * c.h - c.count * a * b for c in children)
    assert missing == {0: 7 * s - 3, 1: s, a - 1: 1}
    for c in children:
        for g in c.grids:
            assert c.x <= g.x < g.x + g.w * g.columns <= c.x + c.w
            assert c.y <= g.y < g.y + g.h * g.rows <= c.y + c.h
            assert (g.w, g.h) in ((a, b), (b, a))
    boxes = intersections(W, H, [(c.x, c.y, c.x + c.w, c.y + c.h) for c in children])
    losses = intersections(
        W, H, [(g.x, g.y, g.x + g.w * g.columns, g.y + g.h * g.rows) for g in grids]
    )
    # Independently derive all marks from the mark spacing and the column losses.
    advance = [(a - 1) * b + i * (2 * a - 1) * b for i in range(s + 1)]
    returns = [advance[0] + b] + [advance[i] + (2 * i + 1 + a) * b for i in range(1, s)]
    assert {x: v - u for x, (u, v) in losses.items()} == {
        **dict.fromkeys(advance, a - 1),
        **dict.fromkeys(returns, 1),
    }
    assert set(boxes) == set(advance) - {advance[1]}
    assert all(boxes[x] == losses[x] for x in boxes)
    check_graph(p, children, advance, returns)
    return len(children), len(grids)


def check_graph(p, children, advance, returns):
    """Check the shifted advance nodes, neutral cuts and all forced high residues."""
    a, b, s, d = p.a, p.b, p.s, p.d
    defect = Counter({0: d + s + 1, p.W: -(d + s + 1)})
    for i, x in enumerate(advance):
        pad = (a - 1) * b if i == 1 else 0
        defect[x - pad] -= d + 1
        defect[x + 1 + pad] += d + 1
    for x in returns:
        defect[x + b] += d
        defect[x - b + 1] -= d
    actual = Counter()
    graph = defaultdict(set)
    edges = 0
    for c in children:
        if len(c.grids) == 4:
            continue
        D = sum(g.rows for g in c.grids if g.w == b)
        if D:
            x, y = c.x, c.x + c.w
            assert x % b == y % b and x % b in (0, 1)
            graph[x].add(y)
            graph[y].add(x)
            actual[x] += D
            actual[y] -= D
            edges += 1
    assert actual == defect
    for w in (0, p.W):
        todo = [w]
        seen = set()
        while todo:
            x = todo.pop()
            if x not in seen:
                seen.add(x)
                todo.extend(graph[x] - seen)
        assert seen == {x for x in graph if x % b == w % b}
    assert edges == len(graph) - 2
    neutral = {x for x in graph if not actual[x]}
    assert neutral == {x + (a - 1) * b + 1 for x in advance[2:-1]}
    assert all(x % a > s and x % b == 1 for x in neutral)
    assert edges == 4 * s + len(neutral)


class WiderTests(TestCase):
    def test_example(self):
        n, p = hierarchy(417, 62, 5, 16)
        self.assertEqual((n, p.boxes, p.grids), (323, 14, 25))
        self.assertTrue(verify_grids(417, 62, 5, 16, n, flat(p)))
        s, d, t = 2, 3, 1
        self.assertEqual(geometry(s, d, t), (14, 25))
        order = [
            (c.x, c.y, c.x + c.w, c.y + c.h)
            for c in (p.box_at(i) for i in range(p.boxes))
        ]
        expected = [
            (0, 32, 64, 62),
            (0, 0, 65, 32),
            (64, 36, 144, 62),
            (65, 0, 417, 5),
            (65, 5, 96, 36),
            (96, 26, 144, 36),
            (144, 26, 273, 62),
            (96, 5, 352, 10),
            (96, 10, 321, 26),
            (273, 26, 321, 41),
            (321, 10, 352, 41),
            (273, 41, 353, 62),
            (352, 5, 417, 37),
            (353, 37, 417, 62),
        ]
        self.assertEqual(order, expected)

    def test_limit_cases(self):
        for args in ((1, 2, 0), (1, 3, 1), (2, 3, 0), (3, 4, 0)):
            p = Plan(*args)
            self.assertEqual(hierarchy(p.W, p.H, p.a, p.b), (p.count, p))
            with self.assertRaises(ValueError):
                WidePlan(*args)
        self.assertEqual(hierarchy(22, 26, 3, 7), (None, None))
        self.assertFalse(verify_hierarchy(22, 26, 3, 7, 1, None))

    def test_normalization(self):
        for s, d, t in ((2, 3, 1), (3, 7, 3), (6, 12, 2)):
            for tr, swap, g in product((False, True), (False, True), (1, 11)):
                p = WidePlan(s, d, t, tr)
                W, H = dimensions(p)
                sides = (p.b, p.a) if swap else (p.a, p.b)
                args = (g * W + g // 3, g * H + g // 2, g * sides[0], g * sides[1])
                self.assertEqual(hierarchy(*args), (p.count, p))
                self.assertTrue(verify_hierarchy(*args, p.count, p))
                self.assertFalse(verify_hierarchy(*args, p.count + 1, p))
                self.assertFalse(verify_hierarchy(*args, p.count, replace(p, t=t + 1)))
                self.assertTrue(verify_grids(*args, p.count, flat(p)))

    def test_geometry(self):
        cases = boxes = grids = 0
        for s in range(2, 16):
            for d in (s + 1, 2 * s + 7, 2**90 + 17):
                for t in (1, 2, 2**150 + 1):
                    count, total = geometry(s, d, t)
                    cases += 1
                    boxes += count
                    grids += total
        self.assertEqual((cases, boxes, grids), (126, 8316, 12978))

    def test_indexed_boundaries(self):
        for s in (2, 3, 4, 7, 2**1025 + 7):
            for tr in (False, True):
                p = WidePlan(s, 3 * s + 1, 2**81 + 1, tr)
                n = p.count
                args = dimensions(p) + (p.a, p.b)
                with patch.object(
                    WidePlan, "_piece", side_effect=AssertionError("expanded")
                ):
                    self.assertTrue(verify_hierarchy(*args, n, p))
                starts = [(0, 0, 0, 7)]
                first = sum(p.box_at(i).count for i in range(7))
                starts.append((7, 14, first, 7 if s == 2 else 6))
                if s >= 3:
                    last = sum(p.box_at(p.boxes - i).count for i in range(1, 10))
                    starts.append((p.boxes - 9, p.grids - 13, n - last, 9))
                if s >= 4:
                    second = sum(p.box_at(i).count for i in range(7, 13))
                    step, rem = divmod(n - last - first - second, s - 3)
                    self.assertEqual(rem, 0)
                    for k in {0, (s - 4) // 2, s - 4}:
                        starts.append(
                            (13 + 8 * k, 24 + 12 * k, first + second + step * k, 8)
                        )
                for j, gidx, tidx, size in starts:
                    for k in range(j, j + size):
                        box = p.box_at(k)
                        for g in box.grids:
                            self.assertEqual(g, p.grid_at(gidx))
                            self.assertEqual(
                                Grid(g.x, g.y, g.w, g.h, 1, 1), p.tile_at(tidx)
                            )
                            tidx += g.columns * g.rows
                            last_tile = Grid(
                                g.x + (g.columns - 1) * g.w,
                                g.y + (g.rows - 1) * g.h,
                                g.w,
                                g.h,
                                1,
                                1,
                            )
                            self.assertEqual(last_tile, p.tile_at(tidx - 1))
                            gidx += 1
                    if j + size == p.boxes:
                        self.assertEqual((gidx, tidx), (p.grids, n))
                for method, end in [
                    (p.box_at, p.boxes),
                    (p.grid_at, p.grids),
                    (p.tile_at, n),
                ]:
                    for bad in (-1, end, False, 2.3):
                        with self.assertRaises(IndexError):
                            method(bad)

    def test_residue_lists(self):
        # External positive, internal, external negative signs.
        initial = {1: [0], 0: [1], -1: [0, 1]}
        final = {1: [0, 1], 0: [0], -1: [1]}
        for left, right in product((-1, 0, 1), repeat=2):
            residues = initial[left] + final[right]
            count = sum(x != y for x, y in pairwise(residues))
            self.assertEqual(count, 1 - left + right + 2 * (left == 1 and right == -1))


if __name__ == "__main__":
    from unittest import main

    if not __debug__:
        raise RuntimeError("enable assertions for the geometry audit")
    main(verbosity=2)
