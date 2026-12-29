"""Check the two profile directions, a family and the 13-grid witness."""
import unittest
from random import Random

from cyclic import Grid, verify_grids
from paper_grids import FRIEDRICH, paper_class, paper_grids, rearrange
from scale_bounds import Scale, inequality, verify


def profile(W, u, v):
    return tuple((W - i*u)//v for i in range(W//u+1))


class TestPaperGrids(unittest.TestCase):
    def test_original(self):
        self.assertTrue(verify_grids(1189, 841, 37, 26, 1038, FRIEDRICH))
        self.assertEqual(len(FRIEDRICH), 13)
        self.assertEqual(sum(g.columns*g.rows for g in FRIEDRICH), 1038)
        self.assertEqual(profile(1189,37,26), profile(868,27,19))
        self.assertEqual(profile(841,37,26), profile(614,27,19))
        self.assertEqual([sum(r+1 for r in profile(W,37,26))
                          for W in (1189,841)], [775,396])
        self.assertIsNone(paper_grids(1189,841,37,26,1039))
        with self.assertRaises(ValueError):
            rearrange((Grid(0,0,4,6,1,2),),37,26,27,19)

    def test_five_comparisons(self):
        rng = Random(1038)
        for _ in range(500):
            x, y = rng.randint(1,50), rng.randint(1,50)
            u, v = 10*x+17*y, 7*x+12*y
            p, q = rng.randint(0,min(x,y)+1), rng.randint(0,y+1)
            W, H = 321*x+548*y-p, 227*x+388*y-q
            same = profile(W,u,v)==profile(1189,37,26) and profile(H,u,v)==profile(841,37,26)
            self.assertEqual(same, paper_class(W,H,u,v))
            self.assertEqual(same, 1<=p<=min(x,y) and 1<=q<=y)
            if same:
                self.assertTrue(verify_grids(W,H,u,v,1038,paper_grids(W,H,u,v,1038)))
                self.assertTrue(verify(W,H,u,v,1039,(Scale(False,27,19,27,19),)))

    def test_binary_parameters(self):
        for x, y in ((1, 1), (2, 1), (2**700, 1), (2**3000-1, 2**3000)):
            u, v = 10*x+17*y, 7*x+12*y
            W, H = 321*x+548*y-1, 227*x+388*y-y
            for A,B,a,b in ((W,H,u,v),(H,W,v,u),(3*H+2,3*W+1,3*u,3*v)):
                out = paper_grids(A,B,a,b,1038)
                self.assertTrue(verify_grids(A,B,a,b,1038,out))
                self.assertEqual(len(out), 13)
                rule = inequality(A,B,a,b,Scale(False,27,19,27,19))
                self.assertEqual(rule.h,rule.v)
                self.assertEqual(rule.bound//rule.h, 1038)
