from functools import lru_cache
from itertools import product
from random import Random
import unittest

from classify import classify
from cyclic import Grid, verify_grids
from four import packing_bounds, verify_plan
from grid_kernel import compress, check
from samples import excluded
from side_three import side_three, _arm, _arm_loss, _small_positive
from test_cyclic import replay
from three import optimum


def skyline(w,h,b,n):
    """Independent cell search on small boards only."""
    if max(w,h)>26 or w*h>600:
        raise ValueError("only for small comparisons")
    w,h = sorted((w,h))
    visits = 0
    lost = [min((z-j*b)%3 for j in range(z//b+1)) for z in range(h+1)]

    @lru_cache(8192)
    def can(heights,want):
        nonlocal visits
        visits += 1
        if visits>60000:
            raise RuntimeError("skyline comparison exceeded its test budget", w,h,b,n)
        if not want:
            return True
        space = w*h-sum(heights)
        slack = space-3*b*want
        if slack < 0 or sum(lost[h-z] for z in heights)>slack:
            return False
        # Each remaining interval on each horizontal line must also be
        # a sum of lengths 3 and b, except for the holes on that line.
        row_loss = 0
        for row in range(min(heights),max(heights)):
            span = 0
            for z in heights:
                if z<=row:
                    span += 1
                else:
                    row_loss += lost[span]
                    span = 0
            row_loss += lost[span]
            if row_loss>slack:
                return False
        y = min(heights)
        x = heights.index(y)
        for width,height in ((3,b),(b,3)):
            if (x+width<=w and y+height<=h
                    and all(v==y for v in heights[x:x+width])):
                next_ = heights[:x]+(y+height,)*width+heights[x+width:]
                if can(next_,want-1):
                    return True
        return space>3*b*want and can(heights[:x]+(y+1,)+heights[x+1:],want)

    try:
        return can((0,)*w,n)
    finally:
        can.cache_clear()


class ThreeCases(unittest.TestCase):
    def test_cell_search(self):
        done = 0
        for b in (4,5,7):
            for W in range(3,12):
                for H in range(3,W+1):
                    plan = side_three(W,H,3,b)
                    n = optimum(plan)
                    self.assertTrue(skyline(W,H,b,n))
                    self.assertFalse(skyline(W,H,b,n+1))
                    replay(self,W,H,3,b,n,plan)
                    done += 1
        self.assertEqual(done,135)
        for W,H,b,n in ((13,13,4,13),(14,14,4,16),(16,16,5,16),
                        (24,22,5,34),(17,13,4,18),(19,16,5,20)):
            self.assertFalse(skyline(W,H,b,n+1))
            gs = side_three(W,H,3,b)
            replay(self,W,H,3,b,n,gs)

    def test_exact_count(self):
        cases = [(62,62,13,97),(24,22,5,34),(84,22,5,122),
                 (43,26,7,53),(61,14,4,70),(61,13,4,65),
                 (16,16,5,16),(25,16,5,26),(24,19,5,30),
                 (37,30,8,45),(32,26,11,24),(27,27,7,34),
                 (22,22,5,32),(32,32,7,48),(42,35,8,61)]
        for W,H,b,n in cases:
            for raw in ((W,H,3,b),(7*H+6,7*W+1,7*b,21)):
                with self.subTest(raw=raw):
                    upper,boxes = packing_bounds(*raw)
                    self.assertEqual((upper,optimum(boxes)),(n,n))
                    self.assertEqual(classify(*raw,n).result,"YES")
                    self.assertEqual(classify(*raw,n+1).result,"NO")
                    self.assertTrue(verify_grids(*raw,n,boxes))
                    self.assertFalse(verify_grids(*raw,n+1,boxes))
                    self.assertEqual(side_three(*raw),boxes)
            boxes = side_three(W,H,3,b)
            replay(self,W,H,3,b,n,boxes)

    def test_arms(self):
        for b in (4,5,7,8,10,11):
            for m,y in product(range(9),range(5*b+1)):
                gs = _arm(b,m,y)
                n = optimum(gs)
                self.assertEqual(m*y-3*n,_arm_loss(b,m,y))
                if n:
                    self.assertTrue(verify_grids(m*b,y,3,b,n,gs))
        for b in (4,7,10,3*2**412+1):
            W,H = 6*b+1,4*b+1
            gs = _small_positive(W,H,b)
            self.assertEqual(optimum(gs)*3*b+b+1,W*H)
            self.assertTrue(verify_grids(W,H,3,b,optimum(gs),gs))

    def test_new_ranges(self):
        # All remainders, both signs and each small quotient needed by
        # the implementation. Containment and separation are checked again.
        tested = 0
        for b in (4,5,7,8,10,11,13,14):
            for q in range(3,9):
                for h in range(3,min(q,7)+1):
                    for r,t in product(range(b),repeat=2):
                        W,H = q*b+r,h*b+t
                        if W<H or (h==3 and ((H-2*b)%3 or (q==3 and (W-2*b)%3))):
                            continue
                        gs = side_three(W,H,3,b)
                        n = optimum(gs)
                        limit = (W*H-min(r*t,(b-r)*(b-t)))//(3*b)
                        self.assertIn(limit-n,(0,1))
                        if h>=5:
                            self.assertEqual(limit,n)
                        self.assertTrue(verify_grids(W,H,3,b,n,gs))
                        self.assertFalse(verify_grids(W,H,3,b,n+1,gs))
                        self.assertLessEqual(len(gs),60)
                        if tested%157==0:
                            replay(self,W,H,3,b,n,gs)
                        tested += 1
        self.assertEqual(tested,10318)

    def test_boundaries(self):
        for W,H,b in ((6,3,4),(7,1,4),(10,9,5),(13,17,4),(14,13,4)):
            z=side_three(W,H,3,b)
            if optimum(z):
                self.assertTrue(verify_grids(W,H,3,b,optimum(z),z))
        with self.assertRaises(ValueError):
            side_three(16,17,3,6)
        with self.assertRaises(ValueError):
            side_three(25,25,0,7)
        self.assertEqual(side_three(5,12,9,21),())

    def test_original_axes(self):
        self.assertEqual(packing_bounds(7,27,10,6),(2,(Grid(0,0,3,5,1,2),)))
        for case in ((7,27,10,6),(5,27,10,6)):
            n,g = packing_bounds(*case)
            self.assertEqual(n,2 if case[0]==7 else 0)
            for m in (1,2,3):
                self.assertEqual(verify_plan(*case,m,g),m<=n)
                self.assertEqual(classify(*case,m).result,"YES" if m<=n else "NO")
        with self.assertRaises(ValueError):
            verify_plan(5,27,10,6,0,())
        for p in (0,1,2**1297):
            families = ((105,175+66*p,22,6,136+52*p),
                        (13*(8+3*p),13*(7+3*p),3,13,242+195*p+39*p*p))
            for *raw,n in families:
                top,gs = packing_bounds(*raw)
                self.assertEqual(top,n)
                self.assertTrue(verify_plan(*raw,n,gs))
                self.assertFalse(verify_plan(*raw,n+1,gs))

    def test_huge(self):
        rng = Random(7177)
        for i in range(30):
            b = 3*(1+rng.getrandbits(1024)) + 1+i%2
            q = 6+3*rng.getrandbits(2048)
            h = 5+rng.getrandbits(1050)
            r,t = rng.randrange(b),rng.randrange(b)
            W,H = q*b+r,h*b+t
            goal = (W*H-min(r*t,(b-r)*(b-t)))//(3*b)
            raw = (7*H+1,7*W+6,7*b,21)
            boxes = side_three(*raw)
            self.assertLessEqual(len(boxes),60)
            self.assertTrue(verify_grids(*raw,goal,boxes))
            self.assertFalse(verify_grids(*raw,goal+1,boxes))
            if i<3:
                z = compress(*raw,boxes)
                self.assertTrue(check(*raw,goal,z,len(boxes)))
                self.assertFalse(check(*raw,goal+1,z,len(boxes)))
        for lam in (1,2):
            b = 3*2**1700+lam
            W = 5*b-3
            goal = (W*W-9)//(3*b)-1
            gs = side_three(W,W,3,b)
            self.assertTrue(verify_grids(W,W,3,b,goal,gs))
            self.assertTrue(excluded(W,W,3,b,goal+1))
            self.assertEqual(optimum(gs),goal)


if __name__ == '__main__':
    unittest.main()
