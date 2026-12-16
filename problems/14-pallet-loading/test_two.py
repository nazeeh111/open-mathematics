import unittest

from cyclic import footprint
from test_cyclic import can_place, replay
from two import two_grids, two_maximum


class SideTwoTests(unittest.TestCase):
    def test_bounded_boards(self):
        for b in (3,5,7,9,11,13):
            for W in range(1,7*b):
                for H in range(1,W+1):
                    n = two_maximum(W,H,2,b)
                    grids = two_grids(W,H,2,b)
                    self.assertLessEqual(len(grids),7)
                    self.assertEqual(sum(g.rows*g.columns for g in grids),n)
                    if W<=12 and H<=10:
                        self.assertTrue(can_place(W,H,2,b,n))
                        self.assertFalse(can_place(W,H,2,b,n+1))
                        replay(self,W,H,2,b,n,grids)

    def test_exceptions(self):
        for b in (7,11,2**1024+1):
            for Q in (3,4):
                W,H = Q*b-2,3*b-2
                n = two_maximum(W,H,2,b)
                self.assertEqual(W*H-2*b*n,footprint(W,H,2,b)+2*b)
                for args in [(H,W,2,b),(9*W+8,9*H+7,9*b,18)]:
                    self.assertEqual(two_maximum(*args),n)
                    self.assertTrue(two_grids(*args))
        self.assertEqual(two_maximum(13,13,2,5),16)
        self.assertEqual(two_maximum(18,13,2,5),22)
        with self.assertRaises(ValueError):
            two_maximum(3,3,2,4)

    def test_very_long(self):
        for w in (2**512,2**512+1):
            for b in (3,7,2**256+1):
                for H in (b-1,b,b+1,2*b-1,2*b,3*b-2,4*b+3):
                    self.assertTrue(two_grids(w,H,b,2))


if __name__=="__main__":
    unittest.main()
