"""Regression tests of the reader, deformation and physical transfer budget."""

from itertools import product
from unittest import TestCase

import movable_strands as mv
from audit_strands import paint, small_instances
from extract_strands import extract
from movable_strands import Spec
from phase_strands import Band, Layout, check_layout, solve
from waste_kernel import Grid, Instance, check_grids

from exchange_strands import replay


class Strands(TestCase):
    def test_exchange(self):
        for a in (5, 7, 9, 17, 2**4096 + 1):
            z, result = replay(a)
            self.assertTrue(check_layout(z, result))

    def test_two_index_orders(self):
        z = Instance(24, 7, 3, 4, 7)
        specs = (Spec(12, 3, 4, 0), Spec(12, 4, None, 3))
        source = Layout(
            (
                Grid(0, 0, 4, 3, 1, 1),
                Grid(16, 0, 4, 3, 2, 1),
                Grid(0, 3, 3, 4, 2, 1),
                Grid(18, 3, 3, 4, 2, 1),
            ),
            ((4, 0, 12, 3), (6, 3, 12, 4)),
        )
        raw = mv.encode(z, specs, source)
        result = mv.read(z, specs, raw, max_edits=0)
        self.assertEqual(result.vacancies, ((3, 3, 12, 4), (4, 0, 12, 3)))
        self.assertFalse(mv.verify(z, specs, raw + "0"))
        for bad in ("", raw[:-1], None, True, b"101", "0" * 500, "+1", "bad", "1" * 3000):
            self.assertFalse(mv.verify(z, specs, bad))

    def test_renewal_inside_a_grid(self):
        # At x=6 two transfers cancel because the middle array also renews.
        z = Instance(12, 14, 2, 3, 28)
        L = Layout(
            (
                Grid(0, 0, 3, 2, 2, 3),
                Grid(6, 0, 2, 3, 3, 2),
                Grid(0, 6, 3, 2, 4, 1),
                Grid(0, 8, 2, 3, 3, 2),
                Grid(6, 8, 3, 2, 2, 3),
            ),
            (),
        )
        self.assertEqual(extract(z, L)[1], 0)
        self.assertEqual(mv._transfers(z, L), (0, []))
        self.assertTrue(mv.verify(z, (), mv.encode(z, (), L), max_edits=0))

    def test_exact_transfer(self):
        z = Instance(5, 6, 2, 3, 5)
        L = Layout((Grid(0, 0, 3, 2, 1, 3), Grid(3, 0, 2, 3, 1, 2)), ())
        self.assertEqual(mv._transfers(z, L), (1, [3]))
        raw = mv.encode(z, (), L)
        self.assertFalse(mv.verify(z, (), raw, max_edits=0))
        self.assertTrue(mv.verify(z, (), raw, max_edits=1))

    def test_both_ends_and_period(self):
        z = Instance(12, 5, 2, 3, 10)
        seq = [Band("A", 0, 12, 1, 0), Band("B", 0, 12, 1, 0)]

        def other(i):
            return ((i, 0, 1), i == 0)

        out = solve(z, seq, [other(0), other(1)])
        self.assertEqual(len(out.grids), 4)
        self.assertEqual({g.x for g in out.grids}, {0, 6})
        self.assertRaises(ValueError, solve, z, seq, [other(0), ((0, 0, 1), False)])
        self.assertRaises(ValueError, solve, z, seq, [((0, 0, 2), True)])

    def test_five_integers(self):
        z = Instance(5, 5, 2, 3, 4)
        layout = Layout(
            (
                Grid(0, 0, 3, 2, 1, 1),
                Grid(0, 2, 2, 3, 1, 1),
                Grid(2, 3, 3, 2, 1, 1),
                Grid(3, 0, 2, 3, 1, 1),
            ),
            ((2, 2, 1, 1),),
        )
        raw = mv.encode(z, (Spec(1, 1),), layout)
        for g in (1, 100, 2**4096 + 7):
            t = Instance(6 * g - 1, 5 * g + g // 2, 3 * g, 2 * g, 4)
            self.assertTrue(check_grids(t, mv.read_pallet(*t, raw)))
            self.assertFalse(mv.verify_pallet(*t[:4], 5, raw))
        self.assertFalse(mv.verify_pallet(1 << 4096, 1 << 4096, 3, 5, 1, "1"))
        self.assertFalse(mv.verify_pallet(2, 3, 1, 1, True, "1"))
        self.assertRaises(ValueError, extract, z, Layout(layout.grids, iter(layout.vacancies)))

    def test_prescribed_and_free(self):
        cases = 0
        for a, b, cap, limit in ((2, 3, 8, 3), (2, 5, 10, 3), (3, 4, 10, 3), (1, 2, 5, 1)):
            for W, H in product(range(1, cap + 1), repeat=2):
                for index, (z, layout) in enumerate(small_instances(W, H, a, b, limit)):
                    if index >= 15:
                        break
                    for free in range(4):
                        specs = tuple(
                            Spec(w, h, None if free & 1 else x, None if free & 2 else y)
                            for x, y, w, h in layout.vacancies
                        )
                        bits = mv.encode(z, specs, layout)
                        new = mv.read(z, specs, bits)
                        paint(z, new)
                        if not free:
                            self.assertEqual(new.vacancies, tuple(sorted(layout.vacancies)))
                        cases += 1
        self.assertEqual(cases, 1572)
