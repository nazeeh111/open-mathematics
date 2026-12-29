"""Regression tests for the rectangular family, against tables and geometry."""

import unittest
from itertools import product

from cyclic import verify_grids
from sample_split import fits, upper
from math import gcd
from split_patterns import Endpoints, Family, recognize, recognize_endpoints


class Patterns(unittest.TestCase):
    def test_examples(self):
        f = recognize(28, 28, 4, 5, 39)
        self.assertEqual(f, Family(2, 2, 1, 1))
        self.assertEqual([f.count_at(i) for i in range(f.size)], [12, 27])
        self.assertEqual([f.rank(k) for k in (11, 12, 13, 27)], [None, 0, None, 1])
        self.assertIsNone(f.layout(17))
        self.assertEqual(f.layout(12).size, 10)
        self.assertEqual(recognize(85, 86, 15, 12, 39), f)
        self.assertEqual(recognize(8, 8, 4, 5, 3).size, 0)
        self.assertIsNone(recognize(28, 28, 4, 5, 38))
        self.assertIsNone(recognize(29, 28, 4, 5, 39))
        self.assertIsNone(recognize(28, 28, 4, 7, 28))

    def test_counts_and_layouts(self):
        boards = totals = layouts = grids_seen = 0
        for t, s, M, N in product(range(2, 5), range(2, 5), range(4), range(4)):
            family = Family(t, s, M, N)
            W, H, a, b, n = family.inputs
            self.assertEqual(recognize(*family.inputs), family)
            allowed = [family.count_at(i) for i in range(family.size)]
            self.assertEqual(allowed, sorted(set(allowed)))
            boards += 1
            for k in range(n+1):
                totals += 1
                self.assertEqual(fits(*family.inputs, k), k in allowed, (family, k))
                self.assertEqual(family.rank(k) is None, k not in allowed)
            for index, k in enumerate(allowed):
                self.assertEqual(family.rank(k), index)
                layout = family.layout(k)
                grids = [layout.grid_at(i) for i in range(layout.size)]
                self.assertTrue(verify_grids(*family.inputs, grids), (family, k))
                self.assertEqual(sum(g.rows*g.columns for g in grids), n)
                self.assertEqual(sum(g.rows*g.columns for g in grids if g.w == b), k)
                self.assertEqual(W*H-n*a*b, a)
                layouts += 1
                grids_seen += layout.size
        print(boards, "boards,", totals, "splits,", layouts, "layouts,",
              grids_seen, "grids")

    def test_boundary(self):
        boards = splits = layouts = 0
        for t, s, M, N in product(range(2, 7), range(2, 7), range(3), range(3)):
            if M*N:
                continue
            family = Family(t, s, M, N)
            W, H, a, b, area = family.inputs
            n = family.optimum
            best = family.boundary()
            self.assertEqual(n, area+1-min(s, t))
            self.assertEqual(len(best), 1 + (s == t))
            self.assertEqual(upper(W, H, a, b), n)
            for k in range(n+1):
                self.assertEqual(fits(W, H, a, b, n, k), k in best, (family, k))
                splits += 1
            for k, grids in best.items():
                self.assertTrue(verify_grids(W, H, a, b, n, grids))
                self.assertEqual(sum(g.rows*g.columns for g in grids), n)
                self.assertEqual(sum(g.rows*g.columns for g in grids if g.w == b), k)
                layouts += 1
            boards += 1
        with self.assertRaises(ValueError):
            Family(2, 2, 1, 1).boundary()
        print(boards, "boundary boards,", splits, "optimal splits,", layouts,
              "optimal layouts")

    def test_large(self):
        m = 2**999 + 23
        f = Family(m, m+1, m+2, m+3)
        W, H, a, b, n = f.inputs
        self.assertEqual(recognize(*f.inputs), f)
        self.assertGreater(n.bit_length(), 5000)
        for index in (0, 1, f.size//2, f.size-2, f.size-1):
            k = f.count_at(index)
            self.assertTrue(fits(*f.inputs, k))
            self.assertFalse(fits(*f.inputs, k+1))
            self.assertEqual(f.rank(k), index)
            g = f.layout(k)
            for i in (0, 1, g.size//2, g.size-2, g.size-1):
                self.assertTrue(verify_grids(W, H, a, b, 1, (g.grid_at(i),)))
        print("Large area floor has", n.bit_length(), "bits")

    def test_validation(self):
        for args in [(1, 2, 1, 1), (2, 3, 0, -2), (2, 3, 1, True)]:
            with self.assertRaises(ValueError):
                Family(*args)
        f = Family(2, 3, 2, 2)
        for i in (-1, False, f.size):
            with self.assertRaises(IndexError):
                f.count_at(i)
        for k in (-1, 0.0, f.inputs[-1]+1):
            with self.assertRaises(ValueError):
                f.rank(k)
        layout = f.layout(f.count_at(1))
        for i in (True, -1, layout.size):
            with self.assertRaises(IndexError):
                layout.grid_at(i)


class EndpointChecks(unittest.TestCase):
    def test_two_endpoints(self):
        f = recognize_endpoints(300, 330, 15, 17, 388)
        self.assertEqual(f, Endpoints(15, 2, 3, 5))
        self.assertIsNone(recognize_endpoints(300, 330, 15, 17, 387))
        self.assertEqual(recognize_endpoints(901, 992, 51, 45, 388), f)
        self.assertIsNone(recognize_endpoints(301, 330, 15, 17, 388))
        self.assertEqual(f.counts, (90, 328))
        self.assertEqual([k for k in range(389) if f.passes(k)],
                         [90, 141, 209, 277, 328])
        self.assertIsNone(f.layout(209))
        self.assertIsNone(f.layout(210))
        with self.assertRaises(IndexError):
            f.layout(90).grid_at(-1)
        with self.assertRaises(ValueError):
            f.layout(1.0)

    def test_parameter_sweep(self):
        boards = splits = layouts = false = nontrivial_c = 0
        cases = list(product(range(2, 8), range(2, 8), range(1, 4)))
        for t, s, d in cases+[(9, 10, 2), (11, 14, 3)]:
            for a in range(4, t*s+1):
                if t*s % a or gcd(a, d) != 1 or d*(t+s) >= a+d:
                    continue
                family = Endpoints(a, d, t, s)
                W, H, a, b, n = family.inputs
                self.assertEqual(recognize_endpoints(*family.inputs), family)
                lo, hi = family.counts
                accepted = 0
                for k in range(n+1):
                    tested = fits(*family.inputs, k)
                    self.assertEqual(family.passes(k), tested, (family, k))
                    if tested:
                        accepted += 1
                        # Sum over one high column and one high row class.
                        x, dx = divmod(k-s*(a+t), b)
                        y, dy = divmod(n-k-t*(a+s), b)
                        self.assertEqual((dx, dy), (0, 0))
                        self.assertEqual(x > 0 and y > 0, lo < k < hi)
                        if x > 0 and y > 0:
                            false += 1
                self.assertEqual(accepted, family.passing_count)
                for k in family.counts:
                    record = family.layout(k)
                    grids = [record.grid_at(i) for i in range(record.size)]
                    self.assertTrue(verify_grids(W, H, a, b, n, grids), (family, k))
                    self.assertEqual(sum(g.rows*g.columns for g in grids), n)
                    self.assertEqual(sum(g.rows*g.columns for g in grids if g.w == b), k)
                    layouts += 1
                nontrivial_c += int(t*s > a)
                boards += 1
                splits += n+1
        print(boards, "endpoint boards,", nontrivial_c, "with c>1,", splits,
              "splits,", layouts, "layouts,", false, "false splits")

    def test_large_gap(self):
        d = 2**511
        r = 2*d+1
        f = Endpoints(r*r, d, r, r)
        self.assertEqual(f.passing_count, d*d+1)
        for k in f.counts:
            self.assertTrue(fits(*f.inputs, k))
            g = f.layout(k)
            for i in (0, g.size//2, g.size-1):
                self.assertTrue(verify_grids(*f.inputs[:4], 1, (g.grid_at(i),)))
        print("Large gap has", (f.passing_count-2).bit_length(), "bits")


if __name__ == "__main__":
    unittest.main()
