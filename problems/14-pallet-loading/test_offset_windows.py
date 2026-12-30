"""Tests for the actual residue and four-corner search."""

from dataclasses import replace
from itertools import product
import unittest

from offset_windows import bounds, corners, decide, grids, verify
from residue_windows import verify_grids


def example(t,d,j):
    a = 930*t+407
    b = d*a+505*t+221
    W,H = (23+j*a)*b-731*t-320, 15*b-55*t-24
    return W,H,a,b,345*d+173+j*H


class OffsetTests(unittest.TestCase):
    def test_first(self):
        self.assertEqual(example(0,1,1),(269720,9396,407,628,9914))
        *walls,n = example(0,1,1)
        p = bounds(*walls)
        self.assertEqual((p.k,p.E,p.nu,p.P,p.upper),(2,75,1,87,n))
        self.assertTrue(verify(*walls,n,p))
        self.assertFalse(verify(*walls,n+1,p))
        self.assertFalse(verify(*walls,n,replace(p,E=True)))
        self.assertFalse(verify(*walls,n,object.__new__(type(p))))
        self.assertTrue(verify_grids(*walls,n,grids(*walls)))
        self.assertIs(decide(*walls,n+1),False)

    def test_all_orders(self):
        examples = ((0,1,0),(1,1,1),(7,31,6),(18,3,4),
                    (2**127,2**181,2**191))
        for (t,d,j),g,turn,swap in product(examples,(1,5),(0,1),(0,1)):
            W,H,a,b,n = example(t,d,j)
            if turn:
                W,H = H,W
            if swap:
                a,b = b,a
            data=(g*W+g//2,g*H+g-1,g*a,g*b)
            p=bounds(*data)
            self.assertEqual(p.upper,n)
            self.assertTrue(verify(*data,n,p))
            self.assertIs(decide(*data,n+1),False)
            gs=grids(*data)
            self.assertTrue(verify_grids(*data,n,gs))
            self.assertFalse(verify_grids(*data,n+1,gs))

    def test_limits(self):
        self.assertIsNone(decide(10,11,2,3,19))
        self.assertIsNone(grids(10,11,2,3))
        with self.assertRaises(ValueError):
            decide(True,999,23,14,5)
        # Empty bottom-left corner. The degree constraint still counts
        # the top-right width. Here there is no matching four-corner plan.
        data=(55,132,13,15)
        p=bounds(*data)
        self.assertEqual((p.upper,p.E,p.nu),(36,2,0))
        self.assertIsNone(p.corner)
        self.assertIs(decide(*data,37),False)
        self.assertIsNone(decide(*data,36))
        self.assertIsNone(grids(*data))

    def test_exact_capacity(self):
        # J=1, alpha=1, modulus U/gcd(U,V)=1.
        for width in range(5,16):
            self.assertEqual(corners(width,5,2,3,1,1,4),(1,1,0))
        self.assertIsNone(corners(4,5,2,3,1,1,4))
        with self.assertRaises(ValueError):
            corners(10,10,2,3,1,1,4)


if __name__=="__main__":
    unittest.main()
