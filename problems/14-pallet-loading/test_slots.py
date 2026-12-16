"""Check the short-side bounds and expand small balanced arrays."""
from dataclasses import replace
from math import gcd
import unittest

from classify import classify
from cyclic import verify_grids
from slots import Patch, near_grid, verify_patches
from test_cyclic import can_place, replay


def tiles(ps,a,b):
    if sum(z.cols*z.rows for z in ps)>2000:
        raise ValueError("only expand a small example")
    return [z.at(i,j,a,b) for z in ps for i in range(z.cols) for j in range(z.rows)]


class SlotTests(unittest.TestCase):
    def test_bounds_and_constructions(self):
        modes = set()
        for w in range(2,11):
            for h in range(2,10):
                for x in range(w):
                    for y in range(h):
                        a,b = max(w,h),max(w,h)+1
                        W,H = w*a+x,h*a+y
                        u,v = w-1,h-1
                        S = x*v+y*u-u*v
                        possible = S>=0 and (S>=v-y or S>=u-2*x) and (S>=u-x or S>=v-2*y)
                        for n,ok in ((w*h,x*h+y*w>=w*h),(w*h-1,possible)):
                            args = W,H,a,b,n
                            answer=near_grid(*args)
                            self.assertIsNotNone(answer,args)
                            self.assertEqual(bool(answer),ok,args)
                            if ok:
                                self.assertTrue(verify_patches(*args,answer))
                                modes.add(len(answer))
                                if n<45:
                                    self.assertTrue(verify_grids(*args,tiles(answer,a,b)),args)
                        U = max(u-x,v-y)
                        if x+y<=U:
                            optimum = (u*h+y if u-x>=v-y else v*w+x)+x*y//(U+1)
                            self.assertTrue(near_grid(W,H,a,b,optimum))
                            self.assertIs(near_grid(W,H,a,b,optimum+1),False)
        self.assertEqual(modes,{1,2,4})

    def test_mixed_frame(self):
        for s in (3,4,6,2**1024):
            w,h = 2*s+2,2*s
            a,b = w,w+1
            W,H = w*a+s,h*a+s
            n = w*h-1
            for A,B in [(W,H),(H,W)]:
                args=A,B,a,b,n
                z=near_grid(*args)
                self.assertEqual(len(z),4)
                self.assertEqual(classify(*args).proof,"balanced patches")
                self.assertTrue(any(0<p.num<p.den for p in z))
                self.assertTrue(verify_patches(5*A+1,5*B+4,5*b,5*a,n,z))
                self.assertFalse(verify_patches(A,B,a,b,n+1,z))
                self.assertIs(near_grid(A,B,a,b,n+1),False)
                if s<10:
                    self.assertEqual(len(replay(self,*args,tiles(z,a,b))),A*B-n*a*b)
                for p in z:
                    self.assertTrue(verify_grids(A,B,a,b,1,[p.at(p.cols-1,p.rows-1,a,b)]))
        self.assertIs(near_grid(17,18,4,5,15),False)
        self.assertIs(near_grid(13,13,3,4,14),False)
        self.assertTrue(near_grid(13,13,3,4,13))
        self.assertEqual(classify(17,18,4,5,15).result,"NO")
        z=near_grid(9,5,2,3,7)
        self.assertTrue(verify_patches(9,5,2,3,7,z))

    def test_critical_cells(self):
        for W in range(1,13):
            for H in range(1,min(10,W)+1):
                for a in range(2,6):
                    for b in range(a+1,8):
                        if gcd(a,b)!=1:
                            continue
                        for n in range(W*H//(a*b)+1,0,-1):
                            ok = can_place(W,H,a,b,n)
                            for args in [(W,H,a,b,n),(3*H+1,3*W+2,3*b,3*a,n)]:
                                answer=near_grid(*args)
                                if answer is not None:
                                    self.assertEqual(bool(answer),ok,args)
                                    if ok:
                                        self.assertTrue(verify_patches(*args,answer))
                            if ok:
                                break

    def test_full_and_bad_certificates(self):
        for s in (1,3,2**1024):
            a,b,w = s+1,s+2,2*s
            A = w*a+s
            args=A,A,a,b,w*w
            z,=near_grid(*args)
            self.assertTrue(verify_patches(*args,(z,)))
            self.assertEqual(z.extent(a,b),(A,A))
            if s<=3:
                replay(self,*args,tiles([z],a,b))
            self.assertFalse(verify_patches(*args,[z,z]))
            self.assertFalse(verify_patches(*args,[None]))
            with self.assertRaises(IndexError):
                z.at(-1,0,a,b)
            for wrong in (dict(num=-1),dict(x=-1),dict(cols=True),dict(y=1),
                          dict(den=0),dict(rows=w+1),dict(num=z.den+1)):
                self.assertFalse(verify_patches(*args,[replace(z,**wrong)]))
        self.assertTrue(near_grid(10,10,2,2,25))
        self.assertIs(near_grid(10,10,2,2,26),False)


if __name__=="__main__":
    unittest.main()
