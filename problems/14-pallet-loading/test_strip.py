import unittest
from math import gcd
from cyclic import verify_grids
from strip import strip_grids,strip_maximum
from test_cyclic import can_place


class StripTests(unittest.TestCase):
    def test_small(self):
        for a in range(2,6):
            for b in range(a+1,8):
                if gcd(a,b)>1:
                    continue
                for W in range(b,13):
                    for H in range(b,W+1):
                        if H>=2*b and H%a + H//b*((b+a-1)//a*a-b)>=a:
                            continue
                        n = strip_maximum(W,H,a,b)
                        self.assertTrue(verify_grids(W,H,a,b,n,strip_grids(W,H,a,b)))
                        self.assertTrue(can_place(W,H,a,b,n))
                        self.assertFalse(can_place(W,H,a,b,n+1), (W,H,a,b))

    def test_integer_partitions(self):
        for b in range(2,11):
            for a in range(1,b):
                for H in range(b,2*b):
                    for W in range(H,38):
                        k = (H-b)//a
                        want = max(i+j+k*((W-i*a)//b+(W-j*a)//b)
                                   +(H//a-2*k)*((W-(i+j)*a)//b)
                                   for i in range(W//a+1) for j in range(W//a+1-i))
                        self.assertEqual(strip_maximum(W,H,a,b),want)
                        self.assertTrue(verify_grids(H,W,b,a,want,strip_grids(H,W,b,a)))

    def test_extreme(self):
        self.assertEqual(strip_maximum(5,5,2,3),4)
        self.assertEqual(strip_maximum(13,7,2,5),8)
        self.assertEqual(strip_maximum(5,4,2,3),3)
        k=2**783
        a,b=k+1,2*k+1
        W,H = (2**2000+123)*b + a, k*2*a
        self.assertTrue(H >= 2*b and H//b==k)
        n = (H//a)*(W//b)+k
        self.assertEqual(strip_maximum(W,H,a,b),n)
        self.assertTrue(verify_grids(W,H,a,b,n,strip_grids(W,H,a,b)))
        self.assertTrue(verify_grids(7*W+6,7*H+1,7*b,7*a,n,strip_grids(7*W+6,7*H+1,7*b,7*a)))
        with self.assertRaises(ValueError):
            strip_grids(14,13,3,4)

if __name__=="__main__":
    unittest.main()
