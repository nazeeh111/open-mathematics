"""Test rational weights, screening of all signs, and the one-rectangle bound."""
from fractions import Fraction
from math import gcd
import unittest

from classify import classify
from cyclic import Grid, verify_grids
from one_tile import last_tile, paired_threshold, sharp_input
from weights import slopes, orientation_bounds, weight_exclusion


class WeightTests(unittest.TestCase):
    def test_approximation(self):
        for m in range(2,60):
            for c in range(1,m):
                if gcd(c,m)!=1:
                    continue
                J=pow(c,-1,m)
                best=(m,m)
                for h in range(1,m):
                    end=tuple(Fraction(s*J*h%m,h) for s in (1,-1))
                    best=tuple(map(min,best,end))
                    self.assertEqual(slopes(m,c,h),(best,end))
        with self.assertRaises(ValueError):
            slopes(7,11,7)

    def test_tied_products(self):
        args=24,41,5,7,28
        grids=[Grid(0,0,5,7,2,3),Grid(14,20,5,7,2,3),
               Grid(10,0,7,5,2,4),Grid(0,21,7,5,2,4)]
        self.assertTrue(verify_grids(*args,grids))
        bounds=orientation_bounds(*args)
        self.assertEqual(bounds[1,-1],(16,12))
        self.assertEqual(bounds[-1,-1][0],18)
        self.assertFalse(weight_exclusion(*args))
        self.assertEqual(classify(*args).result,"YES")
        self.assertFalse(weight_exclusion(41,24,7,5,28))
        self.assertFalse(weight_exclusion(24,41,5,7,27))
        with self.assertRaises(ValueError):
            orientation_bounds(24,41,5,7,27)

    def test_rejection(self):
        for W,H,a,b,n,lb in [(311,301,13,15,480,(504,3)),
                             (479,469,13,24,720,(2,792)),
                             (571,561,13,28,880,(936,4))]:
            self.assertEqual(list(orientation_bounds(W,H,a,b,n).values()),[lb])
            self.assertTrue(weight_exclusion(W,H,a,b,n))
            self.assertTrue(weight_exclusion(H,W,b,a,n))
            t=classify(7*H+6,7*W+1,7*b,7*a,n)
            self.assertEqual((t.result,t.proof),("NO","orientation weights"))

    def test_large(self):
        for k,d in [(1600,9),(10**617,2**1337),(2**287,1)]:
            args=sharp_input(k,d)
            bounds=orientation_bounds(*args)
            self.assertEqual(bounds[1,1][0],(k-1)*d*d*k*(k+1))
            self.assertTrue(weight_exclusion(*args))

    def test_paired_threshold(self):
        a=2**256
        b=a+3
        p=a*b
        R=2**127-1
        T=R+1
        def length(i,j):
            return 1000*10**17*p+i+a*((j-i)*pow(a,-1,b)%b)
        W,H=length(R,T),length(T,R)
        n=(W*H-R*T)//p
        args=W,H,a,b,n
        self.assertIsNone(last_tile(*args))
        self.assertTrue(paired_threshold(*args))
        self.assertTrue(paired_threshold(3*H,3*W+1,3*b,3*a,n))
        self.assertFalse(paired_threshold(W,H,a,b,n-1))
        self.assertEqual(classify(*args).proof,"paired product dissection")


if __name__=="__main__":
    unittest.main()
