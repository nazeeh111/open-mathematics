"""Truth-table, exact mass and sensitivity checks for both explicit formats."""
from fractions import Fraction
from itertools import combinations, product
from unittest import TestCase

from formulas import (binary_polynomial, polynomial_value, cubes, union_value,
                      union_mass, overlap_cap, mixture_dnf, mixture_tree, balance_dnf)
from reduction import Target, RowCode, evaluate, leaves


def fixture():
    code = RowCode(2, 1, 2, (0, 1, 1, 0), (0, 1))
    return Target(2, ((0, 1), (0,), (1,)), code, 1, 4, 1, list_limit=2)


class FormulaTests(TestCase):
    def test_count_and_selector(self):
        o = fixture()
        cap = overlap_cap(o)
        mass = union_mass(o)
        self.assertEqual(cap, 2)
        self.assertEqual(mass, Fraction(536, 8192))
        r, a = o.W * cap, 3
        H = int(mass * (1 << r))
        n, formula = balance_dnf(o, index_bits=a)
        self.assertEqual(n, 32)
        self.assertTrue(all(mask >> o.n & 1 for mask, _ in formula))
        self.assertLessEqual(max(mask.bit_count() for mask, _ in formula),
                             1+max(o.W, a+1))
        # All unused bits in each half are free. The following two
        # enumerations give the full 2^32 count without a Cartesian loop.
        raw_ones = 0
        for x in range(1 << o.n):
            got = union_value(formula, x)
            self.assertEqual(got, o(x))
            raw_ones += got
        aux_ones = 0
        tree = mixture_tree(r, H, a)
        for y in range(1 << r):
            got = union_value(formula, ((y << 1) | 1) << o.n)
            self.assertEqual(got, evaluate(tree, y))
            aux_ones += got
        self.assertEqual(aux_ones, (1 << r)-H)
        self.assertEqual((raw_ones << r)+(aux_ones << o.n), 1 << (n-1))
        self.assertTrue(all(mask < 1 << (o.n+1) or not mask & ((1 << o.n)-1)
                            for mask, _ in formula))

    def test_small_mixtures(self):
        for r in range(1, 10):
            for c in range(r+1):
                for numerator in range(1 << (r-c)):
                    if numerator.bit_count() > 1 << c:
                        with self.assertRaises(ValueError):
                            mixture_dnf(r, numerator, c)
                        continue
                    f = mixture_dnf(r, numerator, c)
                    tree = mixture_tree(r, numerator, c)
                    self.assertLessEqual(leaves(tree), (1 << c)*(r-c+1))
                    self.assertLessEqual(max(mask.bit_count() for mask, _ in f), c+1)
                    zeros = 0
                    for x in range(1 << r):
                        value = union_value(f, x)
                        self.assertEqual(value, evaluate(tree, x))
                        zeros += 1 - value
                    self.assertEqual(zeros, numerator)
        with self.assertRaises(ValueError):
            mixture_dnf(6, 16, 2)
        with self.assertRaises(ValueError):
            mixture_dnf(7, 0, 8)

    def test_parity_and_balance(self):
        o = fixture()
        t = o.compile_cover((0, 1), parity=True)
        poly = binary_polynomial(o)
        self.assertEqual(len(poly), len(set(poly)))
        self.assertLessEqual(max(mask.bit_count() for mask in poly), o.W)
        self.assertLessEqual(len(poly), 1+(len(cubes(o)) << o.W))
        overlaps = 0
        for x in range(1 << o.n):
            hits = sum(o.success(i, x) for i in range(len(o.terms)))
            self.assertLessEqual(hits, overlap_cap(o))
            overlaps += hits > 1
            self.assertEqual(evaluate(t, x), hits & 1)
            for z in (0, 1):
                self.assertEqual(polynomial_value(poly, x | (z << o.n)), (hits & 1) ^ z)
        self.assertEqual(overlaps, 24)

    def test_pivotal_guard(self):
        code = RowCode(2, 1, 2, (0, 1, 1, 0), (0, 1))
        o = Target(6, tuple((i,) for i in range(6) for _ in range(2)),
                   code, 1, 3, 1, list_limit=2)
        first = o.nrows * code.length
        checked = 0
        for depth in range(3):
            for pins in combinations(range(o.n), depth):
                mask = sum(1 << i for i in pins)
                for values in product((0, 1), repeat=depth):
                    val = sum(v << i for i, v in zip(pins, values))
                    j, more, plus = o.force_one(mask, val)
                    pivot = 1 << (first+j*o.guards)
                    self.assertTrue(pivot & more and not pivot & mask)
                    self.assertTrue(all(not t.support & pivot for i, t in enumerate(o.terms)
                                        if i != j))
                    a = val | plus
                    b = a ^ pivot
                    self.assertTrue(o.success(j, a))
                    self.assertFalse(o.success(j, b))
                    checked += 1
        self.assertEqual(checked, 2593)
        self.assertRaises(ValueError, union_mass, Target(0, ((),), code, 0, 1, 2))
