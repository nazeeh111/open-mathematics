import unittest
from cyclic import Grid, verify_grids
from period import reduce_width
from seams import core_width, height_parts, join_core, multiplier


class SeamTests(unittest.TestCase):
    def test_mixed_huge(self):
        a=11
        b=2**1024
        H=b+a*(b//(2*a))
        P=multiplier(a)
        W=(P+2**200)*a*b
        self.assertLess(P,b)
        core=core_width(W,H,b,a)
        self.assertLessEqual(core.width,(P+a)*b)
        self.assertLess(core.width,reduce_width(W,H,a,b).width)
        self.assertEqual(core.height,H)
        self.assertEqual(core.width%core.period,0)
        alpha,beta=height_parts(H,a,b)
        self.assertEqual(beta,1)
        gs=[Grid(0,0,b,a,core.width//b,alpha),Grid(0,H-b,a,b,core.width//a,1)]
        n=W*H//(a*b)
        args=5*W+1,5*H+3,5*b,5*a,n
        full=join_core(*args,gs)
        self.assertTrue(verify_grids(*args,full))
        self.assertEqual(len(full),4)
        self.assertTrue(verify_grids(*args[:4],core.tile_credit,
                          join_core(*args[:4],core.tile_credit,[])))
        with self.assertRaises(ValueError):
            join_core(*args,gs[:1])
        with self.assertRaises(ValueError):
            join_core(*args[:4],n+1,gs)

    def test_pure_and_domain(self):
        a,b=3,7
        for H,parts in [(14,(0,2)),(15,(5,0)),(13,(2,1))]:
            self.assertEqual(height_parts(H,a,b),parts)
            W=17
            self.assertEqual(core_width(W,H,a,b).removed_periods,0)
        with self.assertRaises(ValueError):
            height_parts(16,3,7)
        with self.assertRaises(ValueError):
            height_parts(21,3,7)
        with self.assertRaises(ValueError):
            height_parts(19,4,10)


if __name__=="__main__":
    unittest.main()
