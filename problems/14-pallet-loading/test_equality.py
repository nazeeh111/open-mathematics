from itertools import product
import unittest

from cyclic import Grid, bar_bound, verify_grids
from equality import decide, lift, reduced_decision, shorten
from mixed_strip import SearchLimit
from side_three import side_three
from signed_bands import Strip
from test_cyclic import can_place
from two import two_grids


class TestEquality(unittest.TestCase):
    def test_all_small(self):
        for a,b in ((1,1),(1,4),(2,3),(3,4),(4,5),(4,7),(5,6)):
            for w,h in product(range(1,10),repeat=2):
                n,rem = divmod(w*h-bar_bound(w,h,b),a*b)
                if rem or n<1:
                    continue
                raw = (7*h+3,7*w+6,7*b,7*a,n)
                expected = can_place(w,h,a,b,n)
                try:
                    self.assertEqual(decide(*raw),expected,raw)
                except SearchLimit:
                    self.assertIsNone(reduced_decision(*raw))
                u,v,c,d,m = shorten(*raw)
                self.assertEqual(can_place(u,v,c,d,m),expected)
        with self.assertRaises(ValueError):
            decide(62,62,3,13,98)
        with self.assertRaises(ValueError):
            shorten(7,7,2,3,0)

    def test_neither_orientation(self):
        q = 3*10**25
        self.assertFalse(decide(7*q+1,1,3,7,q//3))
        self.assertFalse(decide(1,7*q+1,7,3,q//3))

    def test_reversed_period(self):
        p = 2**2026
        b = 3+4*p
        W = 2*b+1
        n = 4+4*p
        raw = (5*W+1,5*W+4,5*b,20,n)
        target = shorten(*raw)
        self.assertEqual(target,(7,7,4,3,4))
        seed = side_three(*target[:4])
        grids = lift(*raw,seed)
        self.assertEqual(len(seed),len(grids))
        self.assertTrue(verify_grids(*raw,grids))
        self.assertTrue(decide(*raw))
        with self.assertRaises(ValueError):
            lift(*raw,seed[:-1])
        self.assertEqual(shorten(103,76,7,13,86),(47,34,7,6,38))
        self.assertFalse(decide(103,76,7,13,86))

    def test_no_recursive_promise(self):
        raw = 190,174,9,17,216
        self.assertEqual(shorten(*raw),(91,84,9,8,106))
        self.assertIsNone(reduced_decision(*raw))
        with self.assertRaises(SearchLimit):
            decide(*raw)

    def test_progressions(self):
        cases = 0
        for a,c in ((2,3),(3,4),(4,3),(5,3)):
            for q,h in product(range(2,6),repeat=2):
                for s in (1,-1):
                    for D in range(1,c-1):
                        for F in range(1,c-D):
                            if D+F+a<=c:
                                continue
                            W,H = q*c+s*D,h*c+s*F
                            n,r = divmod(W*H-D*F,a*c)
                            if r:
                                continue
                            src = (W,H,a,c)
                            plan = tuple(two_grids(*src) if min(a,c)==2 else side_three(*src))
                            if not verify_grids(*src,n,plan):
                                continue
                            for k in (1,5,2**193):
                                b = c+a*k
                                args = (q*b+s*D,h*b+s*F,a,b,n+k*q*h)
                                self.assertEqual(shorten(*args),(*src,n))
                                out = lift(*args,plan)
                                self.assertTrue(verify_grids(*args,out))
                                self.assertEqual(len(out),len(plan))
                                cases += 1
        self.assertGreater(cases,20)

    def test_strict_and_tied(self):
        raw = 7,7,2,3,8
        self.assertTrue(decide(*raw))
        self.assertEqual(shorten(*raw),raw)
        self.assertEqual(shorten(18,18,4,5,16),(18,18,4,5,16))
        self.assertEqual(shorten(14,11,3,5,10),(14,11,3,5,10))
        t = Strip(3*10**40*7+5,15,5,7,1)
        self.assertTrue(decide(t.W,t.H,t.a,t.b,t.upper))
        self.assertEqual(lift(12,15,3,4,15,(Grid(0,0,4,3,3,5),)),
                         (Grid(0,0,4,3,3,5),))


if __name__=="__main__":
    unittest.main()
