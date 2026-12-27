"""Regression tests for paired-crossings.tex on the original five inputs."""
from dataclasses import replace
from unittest import TestCase
from unittest.mock import patch

from classify import classify
from cyclic import verify_grids
from effective import decide
from multiples import Plan, bounds, verify
from paired_crossings import Pair


def parameters(u, g, d, ell=None):
    a = (g+1)*u-1
    s, t = a-g-1, a-u
    b = d*a+1
    return (a+s)*b, ((u if ell is None else ell)*a+t)*b, a, b


class PairedTests(TestCase):
    def exact(self, args, count):
        high, record = bounds(*args)
        self.assertEqual((high, record.count), (count, count))
        self.assertTrue(verify(*args, count, record))
        self.assertTrue(verify(*args, 1, record))
        self.assertFalse(verify(*args, count+1, record))
        for i in (0, count//3, count//2, count-1):
            self.assertTrue(verify_grids(*args, 1, [record.tile_at(i)]))
        return record

    def test_examples(self):
        for u, g, d, n in ((5, 8, 10, 205075), (6, 8, 11, 390123),
                           (7, 6, 14, 470441), (8, 5, 15, 548577),
                           (9, 4, 18, 644727), (10, 5, 19, 1361005)):
            W, H, a, b = parameters(u, g, d)
            for args in ((W,H,a,b), (13*H+12,13*W+5,13*b,13*a)):
                record = self.exact(args, n)
                self.assertEqual(record.mode, "paired")
                self.assertEqual(record.transpose, args[0] > args[1])
                for request, answer in ((n, True), (n+1, False)):
                    self.assertEqual(decide(*args, request), answer)
                    self.assertEqual(classify(*args, request).result, "YES" if answer else "NO")

    def test_boundary(self):
        for u, g in ((5, 9), (6, 10), (7, 15), (14, 8), (101, 100)):
            d = 2*u-1+u%2
            for ell in (u-1, u, u+1):
                args = parameters(u, g, d, ell)
                W, H, a, b = args
                self.exact(args, W*H//(a*b)-int(ell < u))
        args = parameters(5, 8, 6)
        high, plan = bounds(*args)
        self.assertEqual((high,plan.count), (123231,123230))
        self.assertFalse(verify(*args, high, plan))

    def test_huge(self):
        for u in (2**132, 2**132+1):
            args = parameters(u, 2**191+101, 2*u)
            W, H, a, b = args
            n = W*H//(a*b)
            with patch.object(Pair, "word", side_effect=AssertionError), \
                    patch.object(Plan, "tile_at", side_effect=AssertionError):
                high, plan = bounds(*args)
                self.assertEqual((high, plan.count, plan.mode), (n, n, "paired"))
                self.assertTrue(verify(*args, n, plan))
                for bad in (replace(plan, a=a-1), replace(plan, s=plan.s+1),
                            replace(plan, transpose=0), replace(plan, periods=u-1),
                            replace(plan, mode="five"), replace(plan, d=2*u+1)):
                    self.assertFalse(verify(*args, n, bad))
            record = self.exact(args, n)
            with self.assertRaises(IndexError):
                record.tile_at(n)
            v = Pair(a,2*u,plan.s,plan.t)
            at = (v.before+v.last+a-1)*b
            for tag, size in v.widths.items():
                for index in (at-1, at):
                    self.assertTrue(verify_grids(*args, 1, [record.tile_at(index)]))
                phase = -u if tag in ('A', 'B') else v.t
                at += size*((v.height-phase)//a)
            self.assertEqual(at, v.count)

    def test_last_supply(self):
        for u in (5, 9, 12, 15):
            W, H, a, b = parameters(u, 46, 2*u+7)
            w = Pair(a, 2*u+7, W//b-a, H//b-u*a)
            last = w.h-1+w.odd
            self.assertEqual(w.F(last), w.left+w.extra)
            self.assertEqual(w.G(w.h), w.right)
            self.assertEqual(w.F(last)+w.G(w.h)+w.final_mid(), w.spare)

    def test_reject(self):
        for dims in ((44,6,35,39), (44,10,34,39), (8,8,5,5)):
            with self.assertRaises(ValueError):
                Pair(*dims)
