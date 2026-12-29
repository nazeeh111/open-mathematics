"""Integer counts, positive supports and independently replayable lower bounds."""
from fractions import Fraction as Q
from itertools import combinations, product
import random
import unittest

from minimum_scales import Minimum, minimum, minimum_scales, verify
from scale_facets import polygon
from scale_bounds import inequality


def accepts(rows, k, l):
    return all(a*k+b*l <= c for a,b,c in rows)


def direct(board, free):
    """Enumerate every boxed point and use no lattice oracle or hull routine."""
    p = polygon(*board)
    K,L = p.caps
    V = [(k, max(l for l in range(L+1) if p.allows(k,l))) for k in range(K+1)]
    points = product(range(K+2-free),range(L+2-free))
    hits = []
    for k,l in points:
        if p.allows(k,l):
            continue
        # Compute the two endpoints in odds coordinates, r = t/(1-t).
        lo,hi = Q(0),None
        for i,j in V:
            if k > i:
                lo = max(lo,Q(j-l,k-i))
            elif k < i:
                c = Q(l-j,i-k)
                hi = c if hi is None else min(hi,c)
            elif l <= j:
                raise AssertionError("expected a failing point")
        assert hi is None or lo < hi
        hits.append((lo,hi))
    # Pack disjoint open intervals, starting at the right.
    total,right = 0,None
    for l,r in sorted(hits,key=lambda lr:-lr[0]):
        if right is None or (r is not None and r <= right):
            right = l
            total += 1
    return total


class Shortest(unittest.TestCase):
    def test_minimum(self):
        rng = random.Random(732)
        for i in range(95):
            a,b = sorted(rng.sample(range(1,8),2))
            board = (rng.randint(b,2*b+2),rng.randint(b,2*b+1),a,b)
            for free in (False,True):
                m = minimum(*board,free_caps=free)
                self.assertTrue(verify(*board,m,free_caps=free))
                self.assertEqual(len(m.rows),direct(board,free),board)
                p = polygon(*board)
                K,L = p.caps
                for k,l in product(range(K+2-free),range(L+2-free)):
                    self.assertEqual(p.allows(k,l),accepts(m.rows,k,l))

    def test_strict_gap(self):
        board = (13,10,2,3)
        obstacles = [(1,18),(9,13),(18,3)]
        p = polygon(*board)
        two = ((1,2,36),(11,10,227))
        three = ((1,2,36),(2,2,43),(4,3,80))
        for k,l in product(range(22),range(20)):
            self.assertEqual(p.allows(k,l),accepts(two,k,l))
            self.assertEqual(p.allows(k,l),accepts(three,k,l))
        for x,y in combinations(obstacles,2):
            self.assertFalse(p.allows(*x))
            self.assertFalse(p.allows(*y))
            self.assertTrue(p.allows(*(Q(i+j,2) for i,j in zip(x,y))))
        for free in (False,True):
            m = Minimum(two,tuple(obstacles[:2]))
            self.assertTrue(verify(*board,m,free_caps=free))
            self.assertEqual(len(minimum(*board,free_caps=free).rows),2)
        self.assertRaises(ValueError,minimum_scales,*board)

    def test_period(self):
        for n in (1,2,4,1<<143):
            for free in (False, True):
                board = (9,6*n,2,3)
                m = minimum(*board,free_caps=free)
                self.assertEqual(len(m.rows),1 if n==1 else 2)
                scaled = (9*7+4,6*n*7+1,21,14)
                self.assertTrue(verify(*scaled,m,free_caps=free))
                tests = minimum_scales(*scaled,free_caps=free)
                self.assertEqual(len(tests),len(m.rows))
                for (a,b,c),s in zip(m.rows,tests):
                    row = inequality(*board,s)
                    self.assertEqual((row.v*a,row.bound*a),(b*row.h,c*row.h))

    def test_invalid(self):
        args = (13,10,2,3)
        m = minimum(*args)
        self.assertTrue(verify(*args,m))
        r,s = m.rows
        a,b = m.excluded
        for x in [None,Minimum((s,), (b,)),Minimum(((1,1,1),s),(a,b)),
                  Minimum((r,r),(a,b)),Minimum((r,s),(a,a)),
                  Minimum(((True,2,36),s),(a,b)),Minimum((r,s),((0,0),b)),
                  Minimum(m.rows,(a,(9,False))),Minimum((r,s),((0,21),b))]:
            self.assertFalse(verify(*args,x))
        self.assertRaises(ValueError,minimum,*args,free_caps=1)
        self.assertRaises(ValueError,minimum,13,1,2,3)


if __name__ == "__main__":
    unittest.main()
