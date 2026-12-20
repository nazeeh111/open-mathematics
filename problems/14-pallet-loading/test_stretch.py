"""Independent cell replay, vacancy tables and adversarial tests for stretch."""
from collections import Counter
from dataclasses import replace
from itertools import product
from math import gcd
from random import Random
import unittest

from cyclic import Grid, footprint, verify_grids
from four import optimum, packing_bounds
from stretch import Seed, extend, from_list, _best
from test_cyclic import can_place, replay


def small_seeds():
    for a in range(2, 5):
        for b in range(a+1, 10):
            if gcd(a,b) > 1:
                continue
            for w in range(b, 10):
                for h in range(w, 14):
                    if any(all((x-j*b) % a for j in range(x//b+1)) for x in (w,h)):
                        continue
                    upper, boxes = packing_bounds(w,h,a,b)
                    if type(boxes) is not tuple:
                        boxes = tuple(z for i in range(boxes.slots) if (z:=boxes.grid_at(i)))
                    if optimum(boxes) != upper:
                        raise AssertionError((w,h,a,b,upper,boxes))
                    yield Seed(w,h,a,b,boxes)


def decompose(w,h,b,holes):
    """Derive both possible signs by differences, without the solver."""
    missing = Counter((x % b, y % b) for x,y in holes)
    for high in (True,False):
        def diff(i,j):
            return missing[i,j] - int(((i<w%b) == high) and ((j<h%b) == high))
        k = min(range(b),key=lambda i: diff(i,0))
        u = [diff(i,0)-diff(k,0) for i in range(b)]
        v = [diff(k,j) for j in range(b)]
        if min(u+v) >= 0:
            if not all(diff(i,j) == u[i]+v[j] for i,j in product(range(b),repeat=2)):
                raise AssertionError("invalid four-corner identity")
            yield high, sum(u)+sum(v)


class StretchTests(unittest.TestCase):
    def test_partial_list(self):
        z = Seed(3,3,1,2,(Grid(0,0,2,1,1,3),Grid(2,0,1,2,1,1)))
        p = from_list(5,5,1,3,[z])
        self.assertEqual(optimum(p),7)
        replay(self,5,5,1,3,7,p)
        self.assertTrue(can_place(5,5,1,3,8))
        self.assertFalse(verify_grids(5,5,1,3,8,p))

    def test_residue_sweep(self):
        rng = Random(1771)
        for _ in range(2400):
            b = rng.randint(1,30)
            u = rng.randrange(b)
            v = rng.randint(u+1,b)
            weights = [(rng.randrange(2*b),rng.randrange(4*b),rng.randrange(30))
                       for _ in range(rng.randrange(12))]
            direct = [0]*b
            for x,w,m in weights:
                for i in range(x,x+w):
                    direct[i%b] += m
            r = _best(u,v,b,weights)
            self.assertEqual(direct[r],max(direct[u:v]))
            self.assertTrue(u <= r < v)

    def test_vacancy_tables(self):
        tested, boards, both, positive = 0, 0, 0, 0
        for z in small_seeds():
            w,h,a,b = z.W,z.H,z.a,z.b
            n = optimum(z.grids)
            self.assertTrue(z.valid())
            holes = replay(self,w,h,a,b,n,z.grids)
            signs = list(decompose(w,h,b,holes))
            self.assertTrue(signs)
            for high,e in signs:
                q,r = divmod(w,b)
                l,t = divmod(h,b)
                self.assertLessEqual(e,8*a*a)
                self.assertEqual(len(holes),(r*t if high else (b-r)*(b-t)) + b*e)
                for m in (1,2):
                    B = b+a*m
                    for i,j in product(range(m+1), repeat=2):
                        if any(d and s <= e for s,d in ((r,i),(b-r,m-i),(t,j),(b-t,m-j))):
                            continue
                        R,T = r+i*a,t+j*a
                        loss = (R*T if high else (B-R)*(B-T)) + B*e
                        for u,v in product((0,a),repeat=2):
                            W,H = (q+u)*B+R, (l+v)*B+T
                            count = (W*H-loss)//(a*B)
                            grids = extend(W,H,a,B,z)
                            self.assertIsNotNone(grids)
                            self.assertEqual(optimum(grids),count)
                            self.assertLessEqual(len(grids),len(z.grids)+4)
                            self.assertTrue(verify_grids(W,H,a,B,count,grids))
                            self.assertFalse(verify_grids(W,H,a,B,count+1,grids))
                            if tested % 53 == 0:
                                new = replay(self,W,H,a,B,count,grids)
                                self.assertIn((high,e),list(decompose(W,H,B,new)))
                            tested += 1
                            both += int(i>0 and j>0 and i<m and j<m)
                            positive += int(e>0)
            boards += 1
        self.assertEqual(boards,216)
        self.assertGreater(tested,4000)
        self.assertGreater(positive,1000)
        self.assertGreater(both,100)

    def test_big(self):
        # 3 x 8 tiles, 37 x 30 board. The witness has high product 30.
        # Extending only low classes leaves this product unchanged.
        z = Seed(37,30,3,8,packing_bounds(37,30,3,8)[1])
        a, b = 3, 8+3*2**2048
        w,h = (4+3*2**1024)*b+5, (3+3*2**513)*b+6
        goal = (w*h-30)//(a*b)
        self.assertEqual(w*h-a*b*goal,30)
        self.assertEqual(footprint(w,h,a,b),30)
        raw = 11*w+3, 11*h+7, 11*b, 11*a
        plan = from_list(*raw, [z])
        self.assertLessEqual(len(plan),7)
        self.assertTrue(verify_grids(*raw,goal,plan))
        self.assertFalse(verify_grids(*raw,goal+1,plan))
        # Extend the result as grids, even though the count is exponential.
        c = b+2**510*a
        x,y = (w//b)*c+5,(h//b)*c+6
        next_plan = extend(x,y,a,c,Seed(w,h,a,b,plan))
        self.assertEqual(len(next_plan),len(plan))
        self.assertTrue(verify_grids(x,y,a,c,(x*y-30)//(a*c),next_plan))

    def test_early_width(self):
        self.assertTrue(can_place(8,9,2,5,6))
        self.assertFalse(can_place(8,9,2,5,7))
        z = Seed(8,9,2,5,packing_bounds(8,9,2,5)[1])
        p = extend(18,9,2,5,z)
        self.assertEqual(optimum(p),15)
        best = packing_bounds(18,9,2,5)[1]
        self.assertTrue(verify_grids(18,9,2,5,16,best))
        self.assertEqual(optimum(from_list(18,9,2,5,[z,Seed(18,9,2,5,best)])),16)
        for k in (1,2,10000):
            self.assertEqual(packing_bounds(15*k,7,3,5)[0],6*k)

    def test_bad_and_swapped(self):
        z = Seed(5,8,3,5,(Grid(0,0,5,3,1,1),Grid(0,5,5,3,1,1)))
        holes = replay(self,5,8,3,5,2,z.grids)
        self.assertEqual(set(decompose(5,8,5,holes)),{(True,2),(False,0)})
        for bad in (None,replace(z,W=3),replace(z,grids=z.grids*2),replace(z,grids=[]),
                    replace(z,b=True),replace(z,H=10**4+1,grids=(Grid(0,0,5,3,1,0),))):
            with self.assertRaises(ValueError):
                extend(8,11,3,8,bad)
        self.assertIsNone(extend(11,11,3,8,z))  # empty high class
        self.assertIsNone(extend(16,11,3,8,z))  # wrong quotient
        self.assertIsNone(extend(8,11,4,8,z))
        # The side that changes may start as the shorter side.
        p = extend(19,16,5,8,Seed(6,6,5,3,(Grid(0,0,3,5,2,1),)))
        self.assertIsNone(p)
        p = extend(16,16,5,8,Seed(6,6,5,3,(Grid(0,0,3,5,2,1),)))
        self.assertTrue(verify_grids(16,16,5,8,2,p))


if __name__ == '__main__':
    unittest.main()
