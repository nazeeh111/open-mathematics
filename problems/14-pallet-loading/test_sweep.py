"""Two sweeps on thin and thick stacks with real changes of track."""
from math import gcd
from random import Random
import unittest

from cyclic import Grid, verify_grids
from sweep import compress, sample, sweep, transpose


class SweepTests(unittest.TestCase):
    def test_random_slab_inputs(self):
        rng = Random(5514)
        moves = 0
        for _ in range(50):
            a = rng.choice((2,3,4))
            b = rng.randrange(93,123)
            while gcd(a,b)>1:
                b += 1
            W,H = 3*b+9, 2*b+3
            # Full-height and full-width irregular stacks, checked against the
            # original separation inequalities after each sweep.
            tiles = []
            m = rng.randint(3, b//a)
            for i in range(m):
                tiles.append(Grid(i*a,rng.randint(0,b),a,b,1,1))
            for j in range(b//a):
                tiles.append(Grid(m*a + rng.randint(0,b//2),j*a,b,a,1,1))
            for j in range(b//a):
                tiles.append(Grid(b+rng.randint(0,b),b+j*a,b,a,1,1))
            def loss(t):
                return (sum(W for _ in range(t,H,b))
                        - sum(g.w for g in tiles for y in range(t,H,b)
                              if g.y<=y<g.y+g.h))
            self.assertEqual(sample(W,H,a,b,tiles),min((loss(i),i) for i in range(b)))
            self.assertTrue(verify_grids(W,H,a,b,len(tiles),tiles))
            first,s = sweep(W,H,a,b,tiles)
            self.assertTrue(verify_grids(W,H,a,b,len(tiles),first))
            second,t = sweep(H,W,a,b,transpose(first))
            self.assertTrue(verify_grids(H,W,a,b,len(tiles),second))
            moves += s+t
        self.assertGreater(moves,0)

    def test_two_sweeps_after_compaction(self):
        a,b=2,101
        tiles = ([Grid(2*i,0,a,b,1,1) for i in range(100)]
                 + [Grid(i%5,101+2*i,b,a,1,1) for i in range(100)])
        grids,s,t = compress(220,310,a,b,tiles)
        self.assertTrue(verify_grids(220,310,a,b,200,grids))
        self.assertLess(len(grids),10)
        with self.assertRaises(ValueError):
            compress(220,310,a,b,tiles+tiles[:1])

    def test_slots_surviving_an_endpoint(self):
        # Vertical members straddle x=b. The short and long slabs meet there.
        a,b=3,151
        tiles = [Grid(3*i, (i*13)%40,a,b,1,1) for i in range(98)]
        first,_ = sweep(305,202,a,b,tiles)
        self.assertTrue(verify_grids(305,202,a,b,len(tiles),first))
        self.assertLess(len(set(g.y for g in first)),10)


if __name__=="__main__":
    unittest.main()
