"""Regression tests for binary two-projection completion."""

import unittest
from itertools import pairwise, product
from random import Random

import projection_verifier as pv
from projection_verifier import complete_projections, verify_projections


class Inputs(unittest.TestCase):
    def test_original_axes_gcd_and_floors(self):
        # Normalized pallet 7 by 4. The original board leaves two remainders.
        h = [[0, 2, 0, 2]]
        self.assertTrue(verify_projections(29, 19, 12, 8, 4, 1, 2, h, []))
        self.assertFalse(verify_projections(29, 19, 12, 8, 5, 1, 2, h, []))
        self.assertFalse(verify_projections(19, 29, 12, 8, 4, 1, 2, h, []))
        self.assertTrue(verify_projections(19, 29, 8, 12, 4, 2, 1, [], h))
        self.assertEqual(h, [[0, 2, 0, 2]])

    def test_bad_original_inputs(self):
        for i, value in product(range(5), (False, True, None, 1.0, -1, 0)):
            raw = [5, 5, 2, 3, 1]
            raw[i] = value
            with self.assertRaises(ValueError):
                verify_projections(*raw, 0, 0, (), ())

    def test_bad_geometry(self):
        for i, value in product(range(7), (None, False, 1.0, -1)):
            case = [8, 8, 2, 3, 4, 0, 0]
            case[i] = value
            self.assertFalse(complete_projections(*case, [], []))
        for case in [
            (0, 4, 1, 2, 2, 0, 0),
            (4, 4, 0, 2, 3, 0, 0),
            (4, 4, 2, 1, 2, 0, 0),
            (4, 4, 2, 2, 1, 0, 0),
            (4, 4, 2, 3, 2, 3, 0),
            (4, 4, 2, 3, 2, 0, 2),
        ]:
            self.assertFalse(complete_projections(*case, [], []))

    def test_malformed_certificate(self):
        bad = [
            None,
            False,
            {},
            "x",
            range(3),
            iter(()),
            (3,),
            [()],
            [(0, 1, 0)],
            [(0, 1, 0, 1, 2)],
            [{0, 1, 2, 3}],
            [(0, 1, 0, True)],
            [(0, -1, 1, 1)],
            [(0, 0, 1, 1)],
            [(0, 1, -1, 1)],
            [(-1, 1, 0, 1)],
            [(0, 1, 0, 0)],
            [(0, 4, 0, 1)],
            [(0, 1, 5, 1)],
            [(0, 1, 0, 4)],
            [(0, 1, 0, 1)] * 2,
        ]
        for i, value in product(range(4), (False, 1.0, [], "1")):
            block = [0, 1, 0, 1]
            block[i] = value
            bad.append([block])
        for blocks in bad:
            self.assertFalse(verify_projections(6, 6, 2, 3, 1, 0, 0, blocks, ()))
            self.assertFalse(verify_projections(6, 6, 2, 3, 1, 0, 0, (), blocks))

    def test_empty(self):
        self.assertTrue(complete_projections(5, 5, 2, 3, 3, 0, 0, (), ()))
        self.assertFalse(verify_projections(5, 5, 2, 3, 1, 0, 0, (), ()))
        self.assertFalse(verify_projections(1, 1, 2, 4, 1, 0, 0, (), ()))

    def test_square_labels(self):
        h = [(0, 2, 0, 1)]
        self.assertTrue(verify_projections(6, 7, 3, 3, 4, 0, 0, h, [(1, 1, 0, 2)]))
        self.assertFalse(verify_projections(6, 7, 3, 3, 4, 0, 0, h, [(0, 1, 0, 2)]))

    def test_one_orientation(self):
        v = [(0, 2, 0, 1)]
        self.assertTrue(verify_projections(2, 7, 2, 3, 2, 2, 1, (), v))
        self.assertTrue(verify_projections(7, 2, 2, 3, 2, 1, 2, v, ()))
        self.assertFalse(verify_projections(2, 7, 2, 3, 1, 1, 1, v, ()))
        self.assertFalse(verify_projections(2, 7, 2, 3, 1, 1, 1, (), [(0, 1, 1, 1)]))


class Constraints(unittest.TestCase):
    def test_same_orientation_touch(self):
        h = [(0, 2, 0, 1), (1, 1, 2, 1)]
        self.assertTrue(verify_projections(6, 4, 2, 3, 3, 0, 0, h, ()))
        h[1] = (1, 1, 1, 1)
        self.assertFalse(verify_projections(6, 4, 2, 3, 3, 0, 0, h, ()))

    def test_opposite_touch(self):
        h = [(0, 1, 0, 1)]
        for p, x, result in ((2, 0, True), (2, 1, False), (0, 3, True), (0, 2, False)):
            self.assertEqual(verify_projections(5, 3, 2, 3, 2, p, 0, h, [(0, 1, x, 1)]), result)

    def test_empty_layer_interrupts_order(self):
        h = [(0, 1, 0, 1), (2, 1, 0, 1)]
        self.assertTrue(verify_projections(8, 4, 2, 3, 2, 0, 0, h, ()))
        self.assertFalse(verify_projections(8, 4, 2, 3, 2, 0, 0, [(0, 3, 0, 1)], ()))

    def test_mixed_choice(self):
        unit = [(0, 1, 0, 1)]
        self.assertTrue(verify_projections(5, 5, 1, 3, 2, 2, 2, unit, unit))
        self.assertFalse(verify_projections(3, 3, 1, 3, 2, 2, 2, unit, unit))

    def test_implication_contradiction(self):
        # At y=3 the two horizontal tiles need eight columns in order.
        # The vertical anchors force them into the six columns [2,8).
        h = [(1, 1, 3, 2), (0, 1, 3, 1)]
        v = [(1, 1, 8, 2), (0, 1, 1, 1)]
        self.assertFalse(verify_projections(11, 5, 1, 4, 1, 3, 0, h, v))
        self.assertTrue(verify_projections(11, 5, 1, 4, 1, 3, 0, h, v[:1]))

    def test_closed_marking_and_zero_strip(self):
        x = pv._Axis(36, 3, 0, ())
        y = pv._Axis(12, 3, 0, ((0, 1, 9, 3),))
        x = pv._mark(x, y, 2)
        self.assertEqual(x.marks, (-1, 2, 3, 4, 5, 11))
        self.assertEqual(x.retained, (0, 2, 3, 4, 5, 6, 11))
        self.assertEqual(pv._windows(x, 2), [(0, 2), (4, 20), (31, 36)])

    def test_sparse_boolean_oracle(self):
        def matches(z, arcs, pairs):
            return all(z[i] <= z[j] for i, j in arcs) and all(
                any((z[i] >= h) ^ flip for i, h, flip in pair) for pair in pairs
            )

        rng = Random(5591)
        for _ in range(300):
            m = rng.randint(2, 6)
            slots = [pv._Slot(i, 1, 3) for i in range(m)]
            arcs = [(i, j) for i in range(m) for j in range(i + 1, m) if rng.randrange(3) == 0]
            for i, j in arcs:
                slots[i].after.append(slots[j])
            formula = pv._Formula()
            pairs = []
            for _ in range(rng.randint(1, 7)):
                pair = [
                    (rng.randrange(m), rng.randint(0, 4), rng.randrange(2)) for _ in range(2)
                ]
                pairs.append(pair)
                x, y = (formula.at_least(slots[i], h) ^ flip for i, h, flip in pair)
                formula.imply(x ^ 1, y)
            formula.order([(i, [slot]) for i, slot in enumerate(slots)])

            truth = any(matches(z, arcs, pairs) for z in product(range(1, 4), repeat=m))
            self.assertEqual(formula.satisfiable(), truth)

    def test_long_implication_chain(self):
        slots = [pv._Slot(i, 1, 2) for i in range(3000)]
        for left, right in pairwise(slots):
            left.after.append(right)
        formula = pv._Formula()
        formula.imply(0, formula.at_least(slots[0], 2))
        formula.order([(i, [slot]) for i, slot in enumerate(slots)])
        self.assertTrue(formula.satisfiable())
        formula.imply(formula.at_least(slots[-1], 2), 1)
        self.assertFalse(formula.satisfiable())


class BinarySizes(unittest.TestCase):
    def test_two_blocks_one_unit_apart(self):
        for N in (1, 2, 31, 1 << 4096):
            W, H = 6 * N, 6 * N + 2
            n = 2 * N * N + N
            v = [(0, 2 * N, 0, N)]
            for delta in (0, -1):
                h = [(0, N, 6 * N + delta, 1)]
                for requested in (1, n, n + 1):
                    ok = delta == 0 and requested <= n
                    self.assertEqual(verify_projections(W, H, 2, 3, requested, 0, 0, h, v), ok)
                    self.assertEqual(verify_projections(H, W, 3, 2, requested, 0, 0, v, h), ok)

    def test_two_block_neighborhood_sizes(self):
        # When the far end 2*N is itself sampled, it marks both adjacent
        # strips. Check that the extra mark survives even for enormous N.
        for N in (30, 31, 32, 1 << 4096, 3 << 4096):
            x = pv._Axis(6 * N, 3, 0, ((0, N, 6 * N, 1),))
            y = pv._Axis(6 * N + 2, 3, 0, ((0, 2 * N, 0, N),))
            x, y = pv._reduce(x, y, 2)
            horizontal = pv._layers(x, y, 2)
            vertical = pv._layers(y, x, 2)
            extra = int(N % 3 == 0)
            self.assertEqual(sum(len(h) for _, h in horizontal), 5 + extra)
            self.assertEqual([len(v) for _, v in vertical], [9 + extra, 9 + extra, 0])

    def test_artificial_block_boundaries(self):
        # Reordering and splitting blocks changes both sets of period cuts.
        # The geometry and the count stay fixed.
        def split(c, origin, d):
            u, v = c // 2, d // 2
            return ((u, c - u, origin + 2 * v, d - v), (0, u, origin, d), (u, c - u, origin, v))

        N = (1 << 1024) + 3
        b = 2 * N + 1
        W, H, n = 2 * N * b, N * b + 2 * N, 2 * N * N + N * N * b
        for delta in (0, -1):
            start = N * b + delta
            for h in (((0, 2 * N, start, N),), split(2 * N, start, N)):
                for v in (((0, N, 0, N * b),), split(N, 0, N * b)):
                    self.assertEqual(verify_projections(W, H, 2, b, n, 0, 0, h, v), delta == 0)

    def test_large_products_before_reduction(self):
        # Two exact grids fill the board. Both block multiplicities, both
        # side lengths and their ratio are too large for a numerical loop.
        a = (1 << 500) + 1
        b = a * (1 << 700) + 1
        K, M, N = (1 << 650) + 17, (1 << 1100) + 3, (1 << 900) + 5
        W, H = K * a * b, N * b + M * a
        n = K * a * M + N * K * b
        h, v = ((0, K * a, N * b, M),), ((0, N, 0, K * b),)
        for p, t in ((0, 0), (12345, 6789), (b - 1, b - 1)):
            x, y = pv._reduce(pv._Axis(W, b, p, h), pv._Axis(H, b, t, v), a)
            self.assertLess(max(x.period, y.period), 100 * a)
            self.assertLess(sum(c * d for _, c, _, d in x.blocks + y.blocks), n)
            self.assertTrue(verify_projections(W, H, a, b, n, p, t, h, v))
            self.assertFalse(verify_projections(W, H, a, b, n + 1, p, t, h, v))
            bad = ((0, K * a, N * b - 1, M),)
            self.assertFalse(verify_projections(W, H, a, b, 1, p, t, bad, v))

    def test_separated_huge_indices(self):
        N = (1 << 2300) + 1
        W, H = 3 * N + 2, 2 * N
        self.assertTrue(
            verify_projections(W, H, 2, 3, N, 0, 0, [(0, 1, 0, N), (N, 1, 0, N)], ())
        )
        self.assertFalse(verify_projections(W, H, 2, 3, 1, 0, 0, [(0, N + 1, 0, N - 1)], ()))
        self.assertFalse(
            verify_projections(
                W, H, 2, 3, 1, 0, 0, [(0, N, 0, N - 1), (N - 1, 1, H - 3, 1)], ()
            )
        )


if __name__ == "__main__":
    unittest.main()
