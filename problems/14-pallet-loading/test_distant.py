import unittest

from classify import classify
from cyclic import bar_bound, verify_grids
from distant import _spec, long_maximum, long_grids, away_maximum, verify_long
from mixed_strip import SearchLimit
from side_three import side_three


class TestDistant(unittest.TestCase):
    def test_replay(self):
        seen = set()
        many = 0
        for a in range(3,7):
            b = 2*a**3+1
            high = 2*(a+26)**18+1
            for h in (1,3,4,6,11,16):
                for t in (a**3,a**3+1):
                    H = h*b+t
                    for r in (0,1,b//2,b-1):
                        q = high + (t+h)%a
                        W = q*b+r
                        raw = 9*H+4,9*W+8,9*b,9*a
                        n = long_maximum(*raw)
                        if n is None:
                            continue
                        top = (W*H-bar_bound(W,H,b))//(a*b)
                        self.assertIn(n,(top-1,top))
                        self.assertEqual(away_maximum(*raw),n)
                        self.assertTrue(verify_long(*raw,n))
                        self.assertFalse(verify_long(*raw,n+1))
                        g = long_grids(*raw)
                        self.assertTrue(verify_grids(*raw,n,g))
                        self.assertFalse(verify_grids(*raw,n+1,g))
                        if a==3:
                            old = side_three(W,H,3,b)
                            self.assertEqual(sum(z.columns*z.rows for z in old),n)
                        spec = _spec(W,H,a,b)
                        if spec:
                            seen.add(spec[1])
                        many += 1
        self.assertTrue({"closed","perfect","exchanges"} <= seen)
        self.assertGreater(many,70)

    def test_rounding(self):
        a,b = 4,1027
        for q in (4*10**61+1,4*2**2030+1):
            W,H = q*b-1,4617
            n = (W*H-518)//(a*b)
            self.assertEqual(long_maximum(W,H,a,b),n-1)
            self.assertEqual(classify(W,H,a,b,n).result,"NO")
            self.assertEqual(classify(W,H,a,b,n-1).result,"YES")
            self.assertTrue(verify_grids(W,H,a,b,n-1,long_grids(W,H,a,b)))
        W = (4*10**46+1)*b
        H = 5*b-518
        p = _spec(W,H,a,b)
        self.assertEqual(p[1],"closed")
        self.assertTrue(verify_grids(W,H,a,b,p[3],long_grids(W,H,a,b)))

    def test_branch_examples(self):
        # A period reduction that leaves m=2 can lose a tile.
        q = 4*10**60+3
        W = 133*q-1
        for H,loss in ((599,1),(1131,0)):
            n = (W*H-66)//532-loss
            self.assertEqual(long_maximum(W,H,4,133),n)
            self.assertTrue(verify_grids(W,H,4,133,n,long_grids(W,H,4,133)))
        self.assertEqual(_spec(133*q-67,599,4,133)[0].sign,1)
        W = 133*(q-1)
        self.assertEqual(W*466%532,0)
        raw = (933,2*W+1,8,266)
        n = W*466//532-1
        self.assertEqual(long_maximum(*raw),n)
        self.assertTrue(verify_grids(*raw,n,long_grids(*raw)))
        W = 257*(5*10**60+4)-1
        n = (W*1413-129)//1285
        self.assertEqual(_spec(W,1413,5,257)[1],"closed")
        self.assertEqual(long_maximum(W,1413,5,257),n)
        self.assertTrue(verify_grids(W,1413,5,257,n,long_grids(W,1413,5,257)))

    def test_growing_both(self):
        a = 3*2**600+1
        b = 16*a**3+1
        W,H = (a**21+1+(a+2)//3)*b-1,5*b-8*a**3-2
        K = 8*a**3+2
        n = (W*H-K)//(a*b)
        self.assertEqual(away_maximum(W,H,a,b),n-1)
        self.assertTrue(verify_long(W,H,a,b,n-1))
        self.assertFalse(verify_long(W,H,a,b,n))
        with self.assertRaises(SearchLimit):
            long_grids(W,H,a,b)

    def test_domain(self):
        self.assertIsNone(long_maximum(62,62,3,13))
        with self.assertRaises(ValueError):
            away_maximum(62,62,3,13)
        with self.assertRaises(SearchLimit):
            away_maximum(8*129+64,6*129+64,4,129)
        with self.assertRaises(ValueError):
            verify_long(61,51,9,4,-1)


if __name__=="__main__":
    unittest.main()
