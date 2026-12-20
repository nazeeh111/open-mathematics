from dataclasses import replace
from itertools import product
from math import gcd
import unittest

from classify import classify
from cyclic import verify_grids
from signed_bands import (Strip, exchange_grids, long_decision, nine, rule,
                          signed_grids, signs, verify_rule)
from test_cyclic import can_place


def interval(W,H,a,b):
    return [(s.sign,rule(s)) for s in signs(W,H,a,b)]


class TestBands(unittest.TestCase):
    def test_900_bit_family(self):
        for p in (1, 2, 10**45, 2**900):
            W,H,a,b = (4*p+1)*1027-1,4617,4,1027
            k = 4617*p+1153
            self.assertEqual(W*H,k*4*1027+518)
            t = Strip(W,H,a,b,-1)
            grids = nine(t)
            self.assertEqual(len(grids),9)
            self.assertTrue(verify_grids(W,H,a,b,k-1,grids))
            self.assertFalse(verify_grids(W,H,a,b,k,grids))
            for n in (1,k-1,k,k+1):
                for raw in ((W,H,a,b),(13*H+3,13*W+12,13*b,13*a)):
                    self.assertEqual(long_decision(*raw,n),n<k)
                    self.assertEqual(verify_rule(*raw,n,t),n<k)
                    z = classify(*raw,n)
                    self.assertEqual(z.result,"YES" if n<k else "NO")

    def test_nine(self):
        checked = 0
        for a in range(3,13):
            for b in range(a+1,4*a+1):
                if gcd(a,b)!=1:
                    continue
                for beta in range(2,a):
                    for D in range(1,a):
                        r,rem = divmod(a+2*D,beta)
                        if rem or r<D or r>=a:
                            continue
                        for F in range(2*(b%a),b-D,a):
                            Q = (r+D)*pow(b,-1,a)%a + a
                            t = Strip(Q*b-D,(beta+2)*b-F,a,b,-1)
                            grids = nine(t)
                            self.assertIsNotNone(grids)
                            self.assertLessEqual(len(grids),9)
                            raw = t.W,t.H,a,b
                            self.assertTrue(verify_grids(*raw,t.upper-1,grids))
                            self.assertFalse(long_decision(*raw,t.upper))
                            self.assertTrue(verify_rule(*raw,t.upper-1,t))
                            checked += 1
        self.assertEqual(checked,1128)
        t = Strip(39,40,6,7,-1)
        self.assertTrue(verify_rule(40,39,6,7,t.upper-1,t))
        self.assertFalse(verify_rule(40,39,6,7,t.upper,t))
        self.assertIsNone(nine(replace(t,sign=1)))

    def test_prefix_walk(self):
        for a in (7,9):
            b = 16*a**3-1
            Q = 10**50*a+(a+3)//2
            t = Strip(Q*b+1,3*b+8*a**3+1,a,b,1)
            self.assertEqual(rule(t),"exchanges")
            self.assertEqual(t.error,0)
            grids = signed_grids(t)
            raw = t.W,t.H,a,b
            self.assertTrue(verify_grids(*raw,t.upper,grids))
            self.assertFalse(verify_grids(*raw,t.upper+1,grids))
            self.assertTrue(verify_rule(*raw,t.upper,t))
            self.assertFalse(verify_rule(*raw,t.upper,replace(t,sign=True)))
            self.assertFalse(verify_rule(*raw,t.upper,replace(t,W=t.W+1)))

    def test_unexpanded_walk(self):
        # An explicit schedule would require exponentially many shifts.
        a = 2**1300+1
        b = 16*a**3-1
        Q = a**21+(a+3)//2
        t = Strip(Q*b+1,3*b+8*a**3+1,a,b,1)
        self.assertEqual(rule(t),"exchanges")
        raw = t.H,t.W,b,a
        self.assertTrue(verify_rule(*raw,t.upper,t))
        self.assertTrue(long_decision(*raw,t.upper))
        self.assertFalse(long_decision(*raw,t.upper+1))

    def test_cut_cases(self):
        for w,h,a,b,n,k in ((35,34,4,9,32,8),(75,76,6,13,72,9),(54,49,4,11,59,9)):
            t = Strip(w,h,a,b,-1)
            self.assertEqual(len(nine(t)),k)
            self.assertTrue(verify_grids(w,h,a,b,n,nine(t)))
            self.assertFalse(long_decision(w,h,a,b,n+1))
        self.assertEqual(interval(25,24,4,7),[(1,"corner"),(-1,"excluded")])
        self.assertTrue(long_decision(25,24,4,7,21))

    def test_remaining_rules(self):
        for W,H,method in ((9,7,"bottom"),(11,9,"corner"),(17,15,"shortened")):
            t = Strip(W,H,3,4,1)
            self.assertEqual(rule(t),method)
            self.assertTrue(verify_grids(W,H,3,4,t.upper,signed_grids(t)))
        self.assertEqual(len(interval(14,11,3,5)),2)
        with self.assertRaises(ValueError):
            exchange_grids(Strip(14,11,3,5,-1),0)
        self.assertIsNone(long_decision(9,3,4,5,1))
        self.assertFalse(verify_rule(100,100,3,4,1,None))

    def test_original_cell_search(self):
        for a,b in ((3,4),(3,5),(4,5),(4,7)):
            for W,H in product(range(b,11),repeat=2):
                high = W*H//(a*b)
                for n in range(max(1,high-1),high+2):
                    z = long_decision(W,H,a,b,n)
                    if z is not None:
                        self.assertEqual(z,can_place(W,H,a,b,n),(W,H,a,b,n))


if __name__ == "__main__":
    unittest.main()
