"""Independent geometry replay of the compressed bands on original inputs."""
import unittest
from dataclasses import replace
from math import gcd

from bands import Bands, one_dimension, verify_bands
from cyclic import bar_bound, representations, verify_grids
from test_cyclic import can_place, replay


def finite(z,W):
    plan = z.families(W)
    if sum(f.count for f in plan)>2000:
        raise ValueError("diagnostic enumeration limited to 2,000 grids")
    return [f.get(i,z.transpose) for f in plan for i in range(f.count)]


class BandsTests(unittest.TestCase):
    def test_two_shorter_examples(self):
        for args in ((19,14,3,4,22),(531,124,13,24,211)):
            W,H,a,b,n=args
            z=one_dimension(*args)
            self.assertTrue(verify_bands(*args,z))
            gs=finite(z,W)
            self.assertTrue(verify_grids(*args,gs))
            self.assertEqual(len(replay(self,*args,gs)),W*H-n*a*b)
            self.assertEqual([z.grid_at(W,i) for i in range(len(gs))],gs)
            self.assertFalse(verify_bands(W,H,a,b,n+1,z))
            self.assertFalse(verify_bands(W-1,H,a,b,n,z))
            self.assertFalse(verify_bands(*args,replace(z,M=0)))
            self.assertFalse(verify_bands(*args,replace(z,transpose=1)))
            self.assertEqual(one_dimension(H,W,b,a,n),replace(z,transpose=True))
            scaled = (W*5+2,H*5+3,a*5,b*5,n)
            self.assertTrue(verify_bands(*scaled,z))

    def test_staggered(self):
        for args in ((165,132,9,13,186),(272,159,11,15,262),
                     (412,237,18,11,493),(684,174,13,22,416)):
            W,H,a,b,n=args
            z=one_dimension(*args)
            self.assertEqual(z.method(W),"staggered")
            self.assertTrue(verify_bands(*args,z))
            self.assertTrue(verify_bands(W+2,H+2,a,b,n,z,(W,H)))
            self.assertFalse(verify_bands(W-1,H,a,b,n,z,(W,H)))
            self.assertIs(one_dimension(W-a*b,H,a,b,n-H),False)
            replay(self,*args,finite(z,W))

    def test_promises(self):
        answers = set()
        for a in range(2,7):
            for b in range(a+1,9):
                if gcd(a,b)>1:
                    continue
                for H in range(b,14):
                    if representations(H,a,b)>1:
                        continue
                    for W in range(H,20):
                        n,k=divmod(W*H,a*b)
                        if not n or not (0<k<a or 0<k==bar_bound(W,H,a)==bar_bound(W,H,b)):
                            continue
                        args = W,H,a,b,n
                        z=one_dimension(*args)
                        if z is None:
                            continue
                        answers.add(bool(z))
                        if z:
                            self.assertTrue(verify_bands(*args,z))
                            replay(self,*args,finite(z,W))
                        if H<=10 and W<=14:
                            self.assertEqual(bool(z),can_place(*args),args)
        self.assertEqual(answers,{False,True})
        with self.assertRaises(ValueError):
            one_dimension(400,501,3,5,20)

    def test_batch_formulas(self):
        branches = set()
        for a in range(3,15):
            for b in range(3,15):
                if gcd(a,b)>1:
                    continue
                p=a*b
                for R in range(1,a):
                    for T in range(1,b):
                        if gcd(R,T)>1:
                            continue
                        for d in range(1,1+min((a-1)//R,(b-1)//T)):
                            # M and C need not be minimal or enforce a unique
                            # line sum in the construction direction.
                            z=Bands(a,b,R,T,d,2*p+b*a,b)
                            self.assertTrue(z.valid())
                            self.assertLessEqual(z.savings,z.ceiling)
                            for k in sorted({z.savings,z.ceiling}):
                                W=z.base-k*p
                                mode=z.method(W)
                                if mode is None:
                                    self.assertGreater(min(R,T),2)
                                    self.assertGreater(k,1)
                                    continue
                                branches.add((mode,R<T))
                                args=W,z.height,a,b,(W*z.height-z.waste)//p
                                self.assertTrue(verify_bands(*args,z))
                                gs=finite(z,W)
                                self.assertTrue(verify_grids(*args,gs),(z,W,gs))
                                self.assertEqual(sum(g.rows*g.columns for g in gs),args[-1])
        self.assertEqual(len(branches),4)

    def test_large_on_promise(self):
        for m in (1, 4, 2**520):
            a = 6*m+7
            b = 2*a-3
            for R,T in ((2,2*m+1),(2*m+1,2)):
                z = Bands(a,b,R,T,1,2*a,b)
                self.assertEqual(z.ceiling,m+1)
                self.assertEqual(z.savings,m)
                W,H = z.base-(m+1)*a*b,z.height
                n = (W*H-z.waste)//(a*b)
                args = (W,H,a,b,n)
                self.assertEqual(z.waste,6*(2*m+1))
                self.assertEqual(z.waste,bar_bound(W,H,a))
                self.assertEqual(z.waste,bar_bound(W,H,b))
                self.assertEqual(representations(H,a,b),1)
                self.assertEqual(one_dimension(*args),z)
                self.assertTrue(verify_bands(*args,z))
                self.assertEqual(z.method(W),"staggered")
                self.assertIs(one_dimension(W-a*b,H,a,b,n-H),False)
                self.assertLessEqual(len(z.families(W)),13)
                for f in z.families(W):
                    for i in (0,f.count//2,f.count-1):
                        self.assertTrue(verify_grids(W,H,a,b,1,[f.get(i)]))
                if m<5:
                    self.assertTrue(verify_grids(*args,finite(z,W)))

    def test_exponential_quotient(self):
        # b=3a+1 gives a^{-1}=-3 mod b. A staggered plan saves one
        # more whole period than the Euclidean plan.
        a = 2**520+1
        b = 3*a+1
        T = a-2
        z = Bands(a,b,2,T,1,4*a,b)
        W = z.base-z.ceiling*a*b
        self.assertEqual(z.method(W),"staggered")
        self.assertEqual(z.ceiling,z.savings+1)
        self.assertGreater(sum(f.count for f in z.families(W)),2**520)
        self.assertLess(len(z.families(W)),18)
        for x in (W,W+a*b):
            z.grid_at(x,0)
            z.grid_at(x,sum(f.count for f in z.families(x))-1)
            for f in z.families(x):
                for i in (0,f.count//2,f.count-1):
                    self.assertTrue(verify_grids(x,z.height,a,b,1,[f.get(i)]))
        self.assertTrue(verify_bands(W,z.height,a,b,(W*z.height-z.waste)//(a*b),z))
        self.assertFalse(verify_bands(W-a*b,z.height,a,b,1,z))
        with self.assertRaises(ValueError):
            finite(z,W)

if __name__=="__main__":
    unittest.main()
