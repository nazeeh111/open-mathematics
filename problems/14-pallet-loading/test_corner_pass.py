"""Exercise exact and open cases without using any class bound as a NO."""

from dataclasses import replace
from math import gcd
import unittest

from corner_pairs import board, bounds
from corner_pass import check, decide, ordinary_width, sweep, Sweep


class TestPassages(unittest.TestCase):
    def test_separation(self):
        args = 113,116,7,9
        self.assertEqual(board(7,4,1,1),args+(208,))
        z = bounds(*args)
        self.assertEqual((z.lower,z.upper),(207,207))
        plan = sweep(*args)
        self.assertEqual(plan.count,208)
        self.assertTrue(check(*args,208,plan))
        self.assertTrue(decide(*args,208))
        self.assertFalse(check(*args,209,plan))
        holes = set((x,y) for x in range(113) for y in range(116))
        for j in range(plan.count):
            g = plan.tile_at(j)
            for x in range(g.x,g.x+g.w):
                for y in range(g.y,g.y+g.h):
                    holes.remove((x,y))
        self.assertEqual(holes,{(35,80),(42,44),(70,71),(77,35)})

    def test_extra(self):
        for a,t,q in ((7,4,2),(9,5,1),(9,6,1),(9,7,2),(11,9,3),(13,11,7)):
            p = t//2
            self.assertIsNone(sweep(*board(a,t,ordinary_width(t)-1,1)[:4]))
            for extra in (0,2):
                W,H,a,b,n = board(a,t,p+extra,q)
                d = 2**201+7
                args = (H*d+d-1,W*d+1,b*d,a*d)
                z = sweep(*args)
                self.assertEqual(z.count,n)
                self.assertTrue(z.transpose)
                self.assertTrue(check(*args,n,z))
                self.assertFalse(check(*args,n,replace(z,t=t+1)))
                self.assertFalse(check(*args,n,object.__new__(Sweep)))
                self.assertRaises(IndexError,z.tile_at,n)
                self.assertRaises(IndexError,z.tile_at,False)
                for i in (0,1,n//2,n-1):
                    g = z.tile_at(i)
                    self.assertIn((g.w,g.h),(args[2:],args[2:][::-1]))
                    self.assertEqual(g.x%gcd(*args[2:]),0)
                    self.assertEqual(g.y%gcd(*args[2:]),0)
                    self.assertTrue(0<=g.x<=args[0]-g.w and 0<=g.y<=args[1]-g.h)

    def test_huge(self):
        r = 2**301+7
        for q in (1, 2**122+9, r+25):
            t = 2*r+1
            args = board(t+2,t,r,q)
            z = sweep(*args[:-1])
            self.assertTrue(check(*args,z))
            n = args[-1]
            for j in (0,1,n//2,n-1):
                g = z.tile_at(j)
                self.assertTrue(0<=g.x<=args[0]-g.w and 0<=g.y<=args[1]-g.h)

    def test_width(self):
        for p,answer in ((1,False),(2,False),(3,True),(4,True)):
            v = board(11,8,p,1)
            self.assertIs(decide(*v),answer)
            self.assertTrue(decide(*v[:4],v[4]-1))
            self.assertFalse(decide(*v[:4],v[4]+1))
        for t in (2,3,6,9):
            v=board(11,t,22,0)
            self.assertFalse(decide(*v))
        self.assertIsNone(decide(43,26,3,7,53))

    def test_last_width(self):
        for r in range(1,18):
            for t in (2*r,2*r+1):
                p = 0
                while r > (1+t%2)*p + p%2:
                    p += 1
                self.assertEqual(ordinary_width(t),p)
                for width in (0,p-1,p,p+1):
                    data = board(2*r+3,t,width,1)
                    self.assertEqual(decide(*data),width>=p)
                    self.assertTrue(decide(*data[:-1],data[-1]-1))
                    self.assertFalse(decide(*data[:-1],data[-1]+1))

    def test_large_cycles(self):
        for s in range(1,5):
            r = 2**154+s
            for t in (2*r+1,4*r):
                p = ordinary_width(t)
                v = board(t+2+int(t%2==0),t,p,1)
                g = 2**35+9
                args = v[1]*g+1,v[0]*g+g-1,v[3]*g,v[2]*g,v[4]
                z = sweep(*args[:4])
                self.assertTrue(check(*args,z))
                self.assertTrue(z.transpose)
                for j in (0,v[4]//2,v[4]-1):
                    z0 = z.tile_at(j)
                    self.assertTrue(0<=z0.x<=args[0]-z0.w)
                    self.assertTrue(0<=z0.y<=args[1]-z0.h)
                    self.assertIn((z0.w,z0.h),(args[2:4],args[3:1:-1]))

    def test_signed_axes(self):
        for r in range(1,11):
            for t in (2*r,2*r+1):
                u = ordinary_width(t)
                for q in (1,u-1,u,u+2):
                    data = board(2*r+3,t,1,q)
                    self.assertEqual(decide(*data),q>=u)
                    plan = sweep(*data[:4])
                    if q>=u:
                        self.assertTrue(check(*data,plan))
                        self.assertEqual(plan.dual,1<u)
                    if q:
                        self.assertTrue(decide(*data[:-1],data[-1]-1))
        self.assertIsNone(decide(*board(13,10,2,2)))
        self.assertFalse(decide(*board(17,14,2,2)))

    def test_bad_input(self):
        for data in ((0,3,7,9,1),(1,0,3,5,1),(3,7,-1,5,1),(3,7,2,3,False)):
            self.assertFalse(check(*data,object.__new__(Sweep)))
        self.assertIsNone(sweep(1,1,1,2))
        self.assertFalse(check(113,116,7,9,208,None))


if __name__ == "__main__":
    unittest.main()
