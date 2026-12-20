"""Independent tuple dynamic programming, color counts and large inputs."""
from itertools import product
from math import gcd
from random import Random
import unittest

from samples import sample_table, excluded, _segments, _deficit
from thin import floor_sum
from three import floor_hull
from cyclic import Grid, verify_grids


def line_scores(W,H,a,b,Q,S):
    """All totals on the sampled lines, with no geometric assumptions."""
    best = {0:0}
    for height in [H]*Q+[W]*S:
        next_ = {}
        for used,score in best.items():
            for v in range(height//b+1):
                j = used+v
                if j>Q*S:
                    break
                gain = (height-b*v)//a
                next_[j] = max(next_.get(j,-1),score+gain)
        best = next_
    return best


def direct_costs(W,H,a,b,n):
    q,r = divmod(W,b)
    h,t = divmod(H,b)
    d = []
    for i,j in product((0,1), repeat=2):
        if (i and not r) or (j and not t):
            d.append(0)
            continue
        Q,S = q+i,h+j
        values = line_scores(W,H,a,b,Q,S)
        M = max((m for m,u in values.items() if u>=n),default=-1)
        if M<0:
            return None
        d.append(Q*S-M)
    mult = ((b-r)*(b-t),(b-r)*t,r*(b-t),r*t)
    if not r or not t:
        return tuple(d),sum(x*y for x,y in zip(d,mult))
    # Independently enumerate the four minima satisfying the corner identity.
    # The a priori cutoffs come from one feasible vector with three entries
    # fixed, and allow for arbitrary weights.
    max_step = 1+sum(d)
    best = None
    for x,y,z in product(*(range(i,i+max_step+1) for i in d[:3])):
        u = 1+y+z-x
        if u>=d[3]:
            score = sum(i*j for i,j in zip((x,y,z,u),mult))
            if best is None or score<best:
                best = score
    return tuple(d),best


class SampleTests(unittest.TestCase):
    def test_projection(self):
        rng = Random(478)
        tried = 0
        for _ in range(470):
            a,b = sorted(rng.sample(range(1,13),2))
            if gcd(a,b)>1:
                continue
            W,H = rng.randrange(b,6*b),rng.randrange(b,6*b)
            n = max(1,(W*H)//(a*b)+rng.randrange(-2,3))
            v = direct_costs(W,H,a,b,n)
            self.assertEqual(sample_table(W,H,a,b,n),v,(W,H,a,b,n))
            self.assertEqual(sample_table(11*W+1,11*H+9,11*b,11*a,n),v)
            tried += 1
        self.assertGreater(tried,270)

    def test_signed_sums(self):
        self.assertEqual(floor_sum(6,8,-7,35),10)
        self.assertEqual(floor_sum(6,8,-7,34),9)
        self.assertFalse(excluded(35,32,7,8,20))
        for a,b in ((3,8),(7,8),(5,14),(13,21)):
            for t in range(-35,35):
                self.assertEqual(floor_sum(20,b,-a,t),sum((t-a*j)//b for j in range(20)))

    def test_orientation_and_strength(self):
        self.assertEqual(sample_table(7,9,3,5,4),((1,1,0,1),23))
        self.assertEqual(sample_table(9,7,3,5,4),((1,0,1,1),23))
        self.assertTrue(excluded(7,9,3,5,4))
        self.assertEqual(sample_table(62,62,3,13,98),((1,0,0,1),139))
        self.assertTrue(excluded(62,62,3,13,98))
        self.assertFalse(excluded(62,62,3,13,97))
        self.assertEqual(sample_table(24,22,3,5,35),((1,0,0,0),3))
        self.assertFalse(excluded(24,22,3,5,35))
        self.assertTrue(excluded(32,26,3,11,25))
        self.assertFalse(excluded(32,26,3,11,24))
        self.assertFalse(excluded(12,12,4,4,9))
        self.assertTrue(excluded(12,12,4,4,10))
        self.assertTrue(excluded(2,5,2,3,2))
        self.assertFalse(excluded(2,5,2,3,1))
        with self.assertRaises(ValueError):
            sample_table(1,5,3,4,1)
        with self.assertRaises(ValueError):
            excluded(5,5,3,4,False)

    def test_exact_margins(self):
        for W,H,a,b in ((15,18,3,5),(17,19,3,4),(47,16,5,7),(81,27,5,7)):
            top = W*H//(a*b)
            q,h = W//b,H//b
            edges = sorted([(m,t,False) for m,t in _segments(H,a,b)]+
                           [(m,t,True) for m,t in _segments(W,a,b)])
            for Q,S in product((q,q+1),(h,h+1)):
                best = line_scores(W,H,a,b,Q,S)
                for n in range(1,top+3):
                    d = min((Q*S-u for u,v in best.items() if v>=n),default=None)
                    self.assertEqual(_deficit(W,H,a,n,Q,S,edges),d)

    def test_binary(self):
        b = 3*2**3072+1
        W = 5*b-3
        target = (W*W-9-b)//(3*b)
        self.assertTrue(excluded(W,W,3,b,target))
        self.assertFalse(excluded(W,W,3,b,target-1))
        a,b = 2**2025+7,2**2025+9
        u,v = 2**1420+11,2**1543+3
        W,H = u*b,v*a
        self.assertFalse(excluded(W,H,a,b,u*v))
        self.assertTrue(verify_grids(W,H,a,b,u*v,(Grid(0,0,b,a,u,v),)))
        self.assertTrue(excluded(W,H,a,b,u*v+1))
        self.assertLess(len(floor_hull(-b,H,a,H//b)),128)


if __name__ == '__main__':
    unittest.main()
