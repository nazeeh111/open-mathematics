"""Replay both directions of the finite-template theorem for at most k grids."""
from dataclasses import replace
from functools import lru_cache
from itertools import product
from math import gcd
from random import Random
import unittest

from cyclic import Grid, verify_grids
from grid_kernel import Seed, best_k, check, compress, expand
from test_cyclic import replay


def score(p):
    return sum(g.columns*g.rows for g in p)


def one(W,H,a,b):
    return max((W//a)*(H//b),(W//b)*(H//a))


def two(W,H,a,b):
    # Two disjoint boxes are separated by a line in one of the axes.
    return max(one(i,h,a,b)+one(w-i,h,a,b)
               for w,h in ((W,H),(H,W)) for i in range(w+1))


def direct(W,H,a,b,k):
    """All positions of small grid rectangles with cell masks."""
    pieces = []
    for w,h in ((a,b),(b,a)):
        for i,j in product(range(1,W//w+1),range(1,H//h+1)):
            m = sum(1 << (x+W*y) for x in range(i*w) for y in range(j*h))
            for x,y in product(range(W-i*w+1),range(H-j*h+1)):
                pieces.append((m << (x+W*y),i*j))

    @lru_cache(None)
    def opt(start, used, left):
        if not left:
            return 0
        ans = 0
        for pos in range(start,len(pieces)):
            mask,n = pieces[pos]
            if not mask & used:
                ans = max(ans,n+opt(pos+1,used|mask,left-1))
        return ans
    return opt(0,0,k)


def random_layout(rng,a,b,count,bits):
    """Side-by-side groups of grids with independent large displacements."""
    layout = []
    x = 0
    for j in range(count):
        w,h = (a,b) if rng.randrange(2) else (b,a)
        x += rng.getrandbits(bits)
        y = rng.getrandbits(bits)
        t = Grid(x,y,w,h,1+rng.getrandbits(bits),1+rng.getrandbits(bits))
        layout.append(t)
        x += t.columns*w
    W = x + rng.getrandbits(bits)
    H = max(g.y+g.rows*g.h for g in layout)+rng.getrandbits(bits)
    if rng.randrange(2):
        W,H = H,W
        layout = [Grid(g.y,g.x,g.h,g.w,g.rows,g.columns) for g in layout]
    return W,H,tuple(layout)


class TemplateTests(unittest.TestCase):
    def test_weight_after_injection(self):
        z = Seed(10,9,2,3,(Grid(0,0,2,3,4,1),Grid(2,3,2,3,1,2)))
        p = expand(16,25,2,5,z,2)
        self.assertEqual(score(p),23)
        replay(self,16,25,2,5,23,p)
        self.assertFalse(check(16,25,2,5,24,z,2))

    def test_unfillable_wall(self):
        z = compress(3,5,2,5,(Grid(0,0,2,5,1,1),))
        self.assertFalse(z.valid())
        self.assertTrue(check(3,5,2,5,1,z,1))

    def test_two(self):
        tested = 0
        for a,b in ((1,2),(1,3),(1,4),(2,3),(2,5),(3,4)):
            for W in range(b,10):
                for H in range(a, min(W,7)+1):
                    expected = two(W,H,a,b)
                    p = best_k(W,H,a,b,2)
                    self.assertEqual(score(p),expected,(W,H,a,b))
                    self.assertLessEqual(len(p),2)
                    replay(self,W,H,a,b,expected,p)
                    if expected:
                        z=compress(W,H,a,b,p)
                        self.assertTrue(check(W,H,a,b,expected,z,2))
                        self.assertFalse(check(W,H,a,b,expected+1,z,2))
                    tested += 1
        self.assertGreater(tested,100)

    def test_huge_pair(self):
        a = 2**2048
        W = 2*a+1
        p = best_k(W,W,a,a+1,2)
        self.assertEqual(score(p),3)
        self.assertTrue(verify_grids(W,W,a,a+1,3,p))
        self.assertFalse(check(4,4,1,2,9,compress(4,4,1,2,(Grid(0,0,1,2,4,2),)),1))
        self.assertTrue(check(4,4,1,2,5,compress(4,4,1,2,(Grid(0,0,1,2,4,2),)),1))

    def test_small(self):
        for W,H,a,b in ((4,4,2,3),(4,5,2,3),(5,5,2,3),(5,6,3,4),
                        (7,5,3,4),(7,6,3,5),(7,7,4,5),(5,5,1,3)):
            ans = best_k(W,H,a,b,3)
            self.assertEqual(score(ans),direct(W,H,a,b,3))
            replay(self,W,H,a,b,score(ans),ans)
        self.assertEqual(best_k(4,5,1,2,0),())
        self.assertEqual(best_k(1,1,2,2,2),())
        self.assertEqual(score(best_k(100,200,10,10,3)),200)
        self.assertEqual(score(best_k(55,56,22,33,2)),3)

    def test_large_reduction(self):
        rng = Random(120017)
        for i in range(94):
            a = rng.randint(1,40)
            b = 2**rng.randint(12,370)*a+1
            k = rng.randint(1,6)
            W,H,gs = random_layout(rng,a,b,k,rng.randrange(10,180))
            self.assertTrue(verify_grids(W,H,a,b,score(gs),gs))
            z = compress(W,H,a,b,gs)
            self.assertEqual(k,len(z.grids))
            self.assertLessEqual(z.b,(2*k+2)*a)
            self.assertLessEqual(max(z.W,z.H),(2*k+1)*a*z.b)
            p = expand(7*W+4,7*H+6,7*b,7*a,z,k)
            self.assertEqual(k,len(p))
            self.assertTrue(verify_grids(W,H,a,b,score(gs),p))
            self.assertTrue(check(W,H,a,b,score(p),z,k))
            self.assertFalse(check(W,H,a,b,score(p)+1,z,k))
            self.assertFalse(check(W,H,a,b,1,z,k-1))

    def test_no_expansion(self):
        a,b = 17, 17*2**2048+5
        u = 2**4096
        W,H = (u+1)*(a*b)+13,(u+4)*b+17
        gs = (Grid(0,0,b,a,u*a,u),Grid(u*a*b,0,a,b,b,u+4))
        z = compress(W,H,a,b,gs)
        self.assertLess(z.b,128)
        self.assertLess(max(z.W,z.H),10000)
        self.assertTrue(check(W,H,a,b,score(gs),z,2))
        p = expand(W,H,a,b,z,2)
        self.assertFalse(check(W,H,a,b,score(p)+1,z,2))
        for bad in (None,replace(z,b=10**6),replace(z,W=True),replace(z,grids=list(z.grids)),
                    Seed(z.W,z.H,a,z.b,(z.grids[0],)*2)):
            self.assertFalse(check(W,H,a,b,1,bad,2))
        with self.assertRaises(ValueError):
            compress(W,H,a,b,(gs[0],gs[0]))

    def test_gaps_and_arms(self):
        # A non-guillotine layout. Its expanded seed keeps all four grids.
        a,b = 5,5*2**360+3
        d = b+a
        arms = (Grid(0,0,b,a,1,1),Grid(b,0,a,b,1,1),
                Grid(a,b,b,a,1,1),Grid(0,a,a,b,1,1))
        z = compress(d,d,a,b,arms)
        p = expand(d,d,a,b,z,4)
        self.assertEqual(score(p),4)
        self.assertTrue(verify_grids(d,d,a,b,4,p))


if __name__ == '__main__':
    unittest.main()
