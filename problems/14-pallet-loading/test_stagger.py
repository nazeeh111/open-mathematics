"""Independent replay of the one-tile interval, including asymmetric remainders."""
from dataclasses import replace
from math import gcd
import unittest
from unittest.mock import patch

from classify import classify
from cyclic import verify_grids
from slots import near_grid, verify_patches
from stagger import Staggered, shape, stagger, verify_stagger
from test_cyclic import can_place, replay
from test_slots import tiles


def family(j,d):
    P,Q,t = 3*j+1,3*j,2*j
    x = P*t-d
    w,h = P+x,Q+1
    return w*w+x,h*w+1,w,w+1,w*h-j


def expand_regions(p):
    if type(p) is tuple:
        return p
    return tuple(box for i in range(p.count) for box in p.region(i))


class StaggerTests(unittest.TestCase):
    def test_extra_tile(self):
        for W,H,a,b,n in ((36,76,7,8,48),(13,17,3,4,18),(31,35,4,5,54),
                          (113,351,16,17,144),(75,169,17,21,34),
                          (68,142,13,15,48),(219,681,31,33,144)):
            for args in ((W,H,a,b,n),(H,W,b,a,n)):
                self.assertIsNone(near_grid(*args))
                p=stagger(*args)
                self.assertIsInstance(p,Staggered)
                self.assertTrue(verify_stagger(*args,p))
                self.assertTrue(verify_stagger(7*args[0]+2,7*args[1]+6,7*b,7*a,n,p))
                boxes=expand_regions(p)
                self.assertTrue(verify_patches(*args,boxes))
                replay(self,*args,tiles(boxes,a,b))
                self.assertIs(stagger(*args[:4],n+1),False)
                self.assertEqual(classify(*args).result,"YES")

    def test_width_remainder(self):
        # The shorter 377 by 274 board fails even the area test.
        self.assertLess(377*274,259*19*21)
        for args in ((378,274,19,21,259),(274,378,21,19,259)):
            p=stagger(*args)
            self.assertTrue(verify_stagger(*args,p))
            self.assertEqual(p.count,1)
            self.assertEqual(p.data.width,378)
            self.assertLess(p.data.a,(p.data.P-1)*(p.data.b-p.data.a))
            boxes=expand_regions(p)
            self.assertTrue(verify_patches(*args,boxes))
            replay(self,*args,tiles(boxes,19,21))
            self.assertEqual(classify(*args).result,"YES")

    def test_exclusion_and_lower(self):
        for args in ((21,27,4,5,28),(60,76,11,14,28),family(2,3),family(3,4)):
            W,H,a,b,n=args
            self.assertIs(stagger(*args),False)
            self.assertEqual(classify(*args).result,"NO")
            lower=(W,H,a,b,n-1)
            p=stagger(*lower)
            self.assertTrue(verify_stagger(*lower,p))
            replay(self,*lower,tiles(p,a,b))

    def test_large(self):
        for j in (2,3,2**256,2**1000):
            args=family(j,j)
            self.assertIs(stagger(*family(j,j+1)),False)
            with patch.object(Staggered,'region',side_effect=AssertionError):
                p=stagger(*args)
                self.assertTrue(verify_stagger(*args,p))
                self.assertEqual(p.count,j+1)
                self.assertFalse(verify_stagger(*args,replace(p,count=j)))
            W,H,a,b,n=args
            for i in (0,j//2,j-1,j):
                for part in p.region(i):
                    z=part.at(part.cols-1,part.rows-1,a,b)
                    self.assertTrue(verify_grids(W,H,a,b,1,[z]))
            if j<4:
                self.assertTrue(verify_grids(*args,tiles(expand_regions(p),a,b)))

    def test_invalid(self):
        args=(36,76,7,8,48)
        p=stagger(*args)
        for i in (-1,p.count,True,1.5):
            with self.assertRaises(IndexError):
                p.region(i)
        for bad in (None,False,replace(p,count=True),replace(p,count=0),
                    replace(p,count=p.count+1),replace(p,data=None),
                    replace(p,data=replace(p.data,x=p.data.x+1)),
                    replace(p,data=replace(p.data,transpose=1)),
                    replace(p,data=replace(p.data,y=1.0))):
            self.assertFalse(verify_stagger(*args,bad))
        for board in ((37,76),(36,77),(12,12),(True,76),(),[0,0]):
            self.assertFalse(verify_stagger(*args,p,board))
        self.assertFalse(verify_stagger(*args[:4],49,p))
        self.assertIsNone(stagger(50,50,1,1,1))

    def test_small_oracle(self):
        # Exact independent search with optional vacancies. Keep boards small.
        seen=set()
        for a in range(2,5):
            for b in range(a+1,2*a):
                if gcd(a,b)>1:
                    continue
                for W in range(b,13):
                    for H in range(b,W+1):
                        z=shape(W,H,a,b)
                        if z is None:
                            continue
                        n=z.lower+1
                        args=W,H,a,b,n
                        p=stagger(*args)
                        self.assertIsNotNone(p,args)
                        self.assertEqual(bool(p),can_place(*args),args)
                        seen.add(bool(p))
                        if p:
                            self.assertTrue(verify_stagger(*args,p))
                        if n>=2:
                            lower=W,H,a,b,n-1
                            pl=stagger(*lower)
                            self.assertTrue(verify_stagger(*lower,pl))
                            self.assertTrue(verify_grids(*lower,tiles(pl,a,b)))
        self.assertIn(False,seen)


if __name__=="__main__":
    unittest.main()
