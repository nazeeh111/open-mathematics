"""Regression tests against the five positive TOPP 55 fields in the article."""

import unittest
from collections import Counter

from audit_covers import example, inspect, raw
from cover_bounds import (
    Plan,
    decide,
    encode,
    exact,
    necessary,
    parameters,
    pieces,
    read,
    second_exact,
    thresholds,
    verify,
)


class TestCovers(unittest.TestCase):
    def test_input_domain(self):
        for args in ((4, 5, 0, 2, 3), (1, 2.0, 3, 4, 5), (1, True, 2, 3, 4)):
            self.assertRaises(ValueError, decide, *args)
            self.assertIsNone(read(*args, "1"))
            self.assertFalse(verify(*args, object()))
        self.assertRaises(ValueError, parameters, 1, 2)
        self.assertRaises(ValueError, parameters, 4, 3)
        self.assertRaises(ValueError, necessary, 4, 5, 0)
        self.assertRaises(ValueError, exact, True, 5)
        self.assertIsNone(decide(7, 11, 2, 2, 10))

    def test_opening(self):
        p = Plan(4, 5, 53, 7, 6, 205, 239)
        self.assertEqual(raw(p), (76037, 2015, 205, 239, 3127))
        self.assertEqual((p.lower_cost, p.block_cost, p.cycle_cost), (35, 35, 36))
        self.assertFalse(decide(76036, *raw(p)[1:]).fits)
        self.assertEqual(decide(*raw(p)).witness, p)
        self.assertTrue(verify(*raw(p), p))
        self.assertTrue(verify(*raw(p)[:4], 1, p))
        self.assertFalse(verify(*raw(p)[:4], 3128, p))

    def test_bit_reader(self):
        p = Plan(4, 5, 53, 7, 6, 205, 239)
        for pp in (p, p._replace(transpose=True)):
            data = raw(pp)
            b = encode(*data, pp)
            self.assertEqual(len(b), 86)
            self.assertEqual(read(*data, b), pp)
            for code in (None, [], b.encode(), b[:-1], "1" + b, b[:-1] + "3", ""):
                self.assertIsNone(read(*data, code))
            for i in range(len(b)):
                z = b[:i] + str(1 - int(b[i])) + b[i + 1 :]
                witness = read(*data, z)
                if witness is not None:
                    self.assertTrue(verify(*data, witness))
                    self.assertEqual(encode(*data, witness), z)
            self.assertRaises(ValueError, encode, *data, pp._replace(a=10))

    def test_bad_records(self):
        p = example(4, 5, 53)

        class Larger(Plan):
            f = 1

        for q in (
            None,
            object(),
            p._replace(transpose=1),
            p._replace(s=True),
            p._replace(p=1),
            p._replace(f=6),
            p._replace(t=0),
            tuple.__new__(Plan, ()),
            tuple.__new__(Plan, (*p, 1)),
            Larger(*p),
            tuple(p),
        ):
            self.assertFalse(verify(*raw(p), q))
        for index in (-1, p.count, 0.5, True):
            self.assertRaises(IndexError, p.tile, index)

    def test_impossible_equalities(self):
        self.assertFalse(exact(11, 16))
        self.assertFalse(second_exact(13, 20))
        for f, s, t, peak in ((11, 16, 29, 19), (13, 20, 62, 40)):
            self.assertEqual(necessary(f, s, t), peak)
            self.assertEqual(necessary(f, s, t * 10), 10 * (peak - 1) + 1)

    def test_tie_and_other_sign(self):
        for sign in (0, -1):
            p = example(5, 8, 17, sign)
            self.assertEqual(decide(*raw(p)).witness, p)
            self.assertFalse(decide(p.upper - 1, *raw(p)[1:]).fits)
            inspect(p, Counter(), True)
        self.assertTrue(exact(1, 7))
        self.assertEqual(necessary(1, 7, 13), 13)

    def test_unpriced_witness(self):
        p = example(4, 5, 53, step=1)
        self.assertIsNone(p.minimum)
        self.assertTrue(verify(*raw(p), p))
        self.assertNotIn(p, thresholds(*raw(p)))
        inspect(p, Counter())

    def test_all_residues(self):
        p = Plan(5, 11, 23, 13, 12, 193, 209)
        self.assertEqual((p.lower, p.upper), (57701, 57701))
        self.assertFalse(decide(p.lower - 1, *raw(p)[1:]).fits)
        self.assertTrue(decide(*raw(p)).fits)
        inspect(p, Counter(), True)
        for j in range(42):
            for rep in (0, 1, 1 << 350):
                t = 42 * rep + j
                if not t:
                    continue
                pp = example(5, 11, t)
                self.assertEqual(pp.upper_cost, t - 11 * t // 42)
                self.assertEqual(pp.minimum, pp.upper)
                self.assertTrue(verify(*raw(pp), pp))
                for i in (0, pp.count // 2, pp.count - 1):
                    x, y, w, h = pp.tile(i)
                    self.assertTrue(0 <= x and x + w <= pp.upper)
                    self.assertTrue(0 <= y and y + h <= pp.height)

    def test_height(self):
        p = example(7, 10, 30, q=12)
        W, H, a, b, n = raw(p)
        slack = min(b - a, a - p.s * (b - a))
        self.assertGreater(slack, 1)
        self.assertIn(p, thresholds(W, H + slack - 1, a, b, n))
        self.assertNotIn(p, thresholds(W, H + slack, a, b, n))
        self.assertIsNotNone(read(*raw(p), encode(*raw(p), p)))

    def test_both_stretches(self):
        for f, s, t in ((7, 9, 89), (9, 23, 84)):
            b = list(pieces(f, s, t))
            self.assertGreater(len(b), 1)
            self.assertTrue(any(q.auxiliary == (s == 23) for q in b))
            p = example(f, s, t)
            for j in (1, 2, p.count // 2, p.count - 1):
                x, y, w, h = p.tile(j)
                self.assertEqual(p._replace(transpose=True).tile(j), (y, x, h, w))


if __name__ == "__main__":
    unittest.main()
