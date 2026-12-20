"""Test both bands using the unmodified grid verifier on the original input."""
import unittest
from dataclasses import replace
from math import gcd
from unittest.mock import patch

from classify import classify
from cyclic import bar_bound,verify_grids
from four import packing_bounds
from side_three import side_three
from three import optimum
from two_band import TwoBand, two_band, two_band_upper, verify_two_band


def boxes(t):
    return tuple(z for i in range(t.slots) if (z:=t.grid_at(i)) is not None)


class TwoBandTests(unittest.TestCase):
    def replay(self,args,expected=None):
        plan = two_band(*args)
        self.assertIsNotNone(plan,args)
        n = plan.count
        if expected is not None:
            self.assertEqual(n,expected,args)
        self.assertEqual(n,two_band_upper(*args))
        self.assertTrue(verify_two_band(*args,n,plan))
        self.assertFalse(verify_two_band(*args,n+1,plan))
        gs = boxes(plan)
        self.assertEqual(optimum(gs),n,args)
        self.assertTrue(verify_grids(*args,n,gs))
        self.assertFalse(verify_grids(*args,n+1,gs))
        return plan

    def test_signed(self):
        for a,b,N,W,n in [(6,11,3,15890,9629),(7,11,3,18525,10345),
                           (7,11,3,18500,10331),(7,11,2,12344,5771),
                           (7,17,4,28579,14889)]:
            H = 2*b+N*a
            t = self.replay((W,H,a,b),n)
            self.replay((8*H+6,8*W+7,8*b,8*a),n)
            _,x,peel,z = t._parts()
            if W==15890:
                self.assertEqual(t.count,(W*H-bar_bound(W,H,b))//(a*b)-1)
            if W==18525:
                self.assertFalse(t.positive)
            if W==18500:
                self.assertTrue(peel)
                self.assertEqual((2*x-(b-W%b),z.W),(86,18403))
            if W==12344:
                self.assertTrue(peel)
                self.assertEqual(z.C,2)
            if W==28579:
                self.assertEqual(z.error,5)

    def test_band_order_and_zero_step(self):
        x = self.replay((6609,34,3,11))
        allocation = x._parts()[-1]._allocation()
        self.assertEqual(allocation.prefix(1),(6,0))
        x = self.replay((15840,40,6,11))
        self.assertEqual(x.slots,26)

    def test_adjustments(self):
        for a,b,N,W,initial in [(10,31,5,74525,-1),(10,19,3,45715,1),
                                 (5,7,2,5628,1),(8,23,5,58925,1)]:
            t = self.replay((W,2*b+N*a,a,b))
            self.assertEqual(t._parts()[3].first,initial*b)

    def test_lower_and_upper_at_shorter_widths(self):
        for a in range(3,8):
            for b in range(a+1,3*a):
                if gcd(a,b)>1:
                    continue
                for N in range(b//a+1,2*b//a+1):
                    H = 2*b+N*a
                    for W in (3*b,3*b+1,5*b-1,8*b-3):
                        args = (W,H,a,b)
                        n = two_band_upper(*args)
                        self.assertIsNone(two_band(*args))
                        self.assertGreaterEqual(n,optimum(packing_bounds(*args)[1]),args)
                        if W<4*b or not any((W-i*b)%a==0 for i in range(W//b+1)):
                            continue
                        for k in (0,1):
                            wide = W+((4*(N-b//a)+4)*20+k)*a*b
                            self.assertEqual(n+(wide-W)//(a*b)*H,
                                             two_band_upper(wide,H,a,b))

    def test_known_optima(self):
        for b in [4,5,7,11,13]:
            for N in range(b//3+1,2*b//3+1):
                H=2*b+3*N
                for W in (2000*b+1,2001*b-2):
                    args=(W,H,3,b)
                    self.replay(args,optimum(side_three(*args)))

    def test_dispatch(self):
        for W,H,a,b,n in [(105,45,7,12,55),(15890,40,6,11,9629),
                           (18500,43,7,11,10331)]:
            self.assertEqual(classify(W,H,a,b,n).result,"YES")
            self.assertEqual(classify(W,H,a,b,n+1).result,"NO")

    def test_threshold_and_damage(self):
        a,b = 6,11
        W,H = 12*20*a*b,40
        args = W,H,a,b
        t = self.replay(args)
        self.assertIsNone(two_band(W-1,H,a,b))
        self.assertIsNone(two_band(17,16,4,7))
        for z in (None,False,replace(t,H=True),replace(t,a=5),replace(t,W=W+1),
                  replace(t,positive=not t.positive),replace(t,transpose=0)):
            self.assertFalse(verify_two_band(*args,1,z))
        for i in (t.slots,-1,True):
            with self.assertRaises(IndexError):
                t.grid_at(i)
        with self.assertRaises(ValueError):
            two_band(-1,H,a,b)

    def test_no_expansion(self):
        a = 2**512
        b = a*a+1
        H = 2*b+2*a*a
        W = 200*a*a*b+1
        args = (W,H,b,a)
        t = two_band(*args)
        self.assertGreater(t.slots,a)
        with patch.object(TwoBand,"grid_at",side_effect=AssertionError):
            self.assertTrue(verify_two_band(*args,t.count,t))
            self.assertFalse(verify_two_band(*args,t.count+1,t))
        for j in (0,t.slots//2,t.slots-21):
            gs = [p for i in range(j,j+21) if (p:=t.grid_at(i))]
            self.assertTrue(verify_grids(*args,1,gs))


if __name__=="__main__":
    unittest.main()
