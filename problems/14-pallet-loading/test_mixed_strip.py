from dataclasses import replace
from functools import lru_cache
from itertools import product
from unittest.mock import patch
import unittest

from cyclic import verify_grids
from mixed_strip import (Block, Budget, Seed, SearchLimit, find, limits, replay,
                         restore, scan, valid, walls)
from signed_bands import Strip


def independent(W,H,a,b,c,r,xref,E):
    """Use a cell bit mask and exact vacancy targets on the two samples."""
    if W*H>80:
        raise ValueError("small cell comparisons only")
    shapes = [(u,v,sum(((1<<u)-1)<<(W*j) for j in range(v)))
              for u,v in {(b,a),(a,c)}]

    @lru_cache(4096)
    def go(free,miss):
        if not free:
            return miss==E
        p = (free & -free).bit_length()-1
        y,x = divmod(p,W)
        for u,v,t in shapes:
            if x+u<=W and y+v<=H and (t<<p)&free==t<<p:
                if go(free^(t<<p),miss):
                    return True
        z = miss+int(x%b==xref)
        return y%c!=r and z<=E and go(free^(1<<p),z)
    return go((1<<(W*H))-1,0)


class TestMixed(unittest.TestCase):
    def test_scan(self):
        for s in [1,-1]:
            for q,S,D,C,c in product((1,2),(1,2),(1,2),(1,2),(2,3)):
                t = Strip(4*5+s*D,S*5+s,2,5,s)
                if not t.valid():
                    continue
                W,H = walls(t,Seed(q,D,C,c,0,()))
                x = D if s==1 else 0
                for row in range(int(s==1),c-int(s==-1)):
                    for E in (0,1):
                        a = independent(W,H,t.a,D+C,c,row,x,E)
                        result = scan(t,E,q,D,C,c,row,Budget(70000,15))
                        self.assertEqual(a,result is not None,(t,E,q,D,C,c,row))

    def test_small_c(self):
        t = Strip(19,15,5,7,1)
        c,N,T,end = limits(t,0)
        self.assertEqual(c,2)
        self.assertGreaterEqual(end,T)
        self.assertEqual(N,t.Q)
        z = find(t)
        self.assertEqual(z.c,2)
        self.assertTrue(valid(t,0,z))
        grids = restore(t,0,z)
        self.assertEqual(len(grids),4)
        self.assertEqual(sum(g.columns*g.rows for g in grids),8)
        self.assertIsNotNone(replay(76,62,28,20,8,t,0,z))
        self.assertIsNone(replay(76,62,28,20,9,t,0,z))
        self.assertIsNone(replay(75,62,28,20,8,t,0,z))
        self.assertIsNone(replay(19,15,5,7,1,t,1,z))
        for bad in (None,replace(z,Q=True),replace(z,D=0),replace(z,row=0),
                    replace(z,c=1),replace(z,blocks=z.blocks[:-1]),
                    replace(z,blocks=z.blocks+z.blocks[:1]),
                    replace(z,blocks=(replace(z.blocks[0],wide=1),)+z.blocks[1:])):
            self.assertFalse(valid(t,0,bad))
        with self.assertRaises(ValueError):
            restore(t,0,replace(z,C=1))

    def test_excess(self):
        for t in (Strip(11,11,2,3,-1),Strip(11,11,2,3,1)):
            z = find(t,t.error,Budget(70000,24))
            self.assertTrue(valid(t,t.error,z))
            self.assertTrue(verify_grids(11,11,2,3,t.upper,restore(t,t.error,z)))
        self.assertIsNone(find(Strip(14,11,3,5,-1)))
        with self.assertRaises(SearchLimit):
            find(Strip(19,15,5,7,1),budget=Budget(0,80))

    def test_before_limits(self):
        q = 10**60
        t = Strip(101*q+1,10190,100,101,1)
        self.assertEqual(t.error,0)
        with patch("mixed_strip.limits",side_effect=AssertionError("late extent check")):
            with self.assertRaises(SearchLimit):
                find(t)
            self.assertIsNone(find(Strip(7*2**1000+1,8,3,7,1),0))
            from equality import decide
            with self.assertRaises(SearchLimit):
                decide(101*q+1,10190,100,101,(10190*q+100)//100)
        c,N,T,U = limits(t,0)
        self.assertEqual((c,N,T,U),(101,q,100,100))
        from mixed_strip import _capped_power
        for base,e,cap in product(range(1,12),range(10),range(1,40)):
            self.assertEqual(_capped_power(base,e,cap),min(base**e,cap))
        self.assertEqual(_capped_power(3,2**4000,10),10)

    def test_competing_sign(self):
        t = Strip(25,24,4,7,1)
        z = Seed(3,4,3,7,3,(Block(0,0,True,3,6),Block(21,0,False,1,3)))
        self.assertTrue(valid(t,0,z))
        self.assertTrue(verify_grids(74,76,21,12,21,replay(74,76,21,12,21,t,0,z)))
        self.assertIsNone(replay(74,76,21,12,22,t,0,z))

    def test_giant(self):
        # Expand the two horizontal parts, vertical period and number of
        # horizontal periods. The target count must be checked on raw units.
        z = find(Strip(19,15,5,7,1))
        K = 2**900
        b = 7+15*K
        t = Strip((2+5*K)*b+5+5*K,2*b+1,5,b,1)
        self.assertEqual(t.error,0)
        self.assertTrue(valid(t,0,z))
        raw = (11*t.H+5,11*t.W+6,11*b,55)
        g = replay(*raw,t.upper,t,0,z)
        self.assertLessEqual(len(g),6)
        self.assertTrue(verify_grids(*raw,t.upper,g))
        self.assertIsNone(replay(*raw,t.upper+1,t,0,z))
        # One block of exponentially many tiles in the seed itself.
        z1 = Seed(2+5*K,5,2,2,1,(Block(0,0,True,2+5*K,1),
                                  Block((2+5*K)*7,0,False,1,2)))
        self.assertTrue(valid(t,0,z1))
        self.assertEqual(len(replay(*raw,t.upper,t,0,z1)),2)


if __name__=="__main__":
    unittest.main()
