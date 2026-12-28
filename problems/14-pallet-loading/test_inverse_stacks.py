"""Original-input tests for mixed vacancies and modular inverses."""
from dataclasses import replace
from math import gcd
from unittest import TestCase
from unittest.mock import patch

from audit_turns import check
from classify import classify
from cyclic import verify_grids
from effective import decide
from inverse_stacks import Inverse, bounds, verify
import multiples
from staggered_grids import Staggered


def family(z, K, J, long):
    h = z*z
    M = h*(z*(z-1)+1)
    x = 2*M+1
    t = (2*h+1)*M+h
    a = 2*t+2*h+1
    b = (x+1 if long else 2)*a-(a-1)//h
    assert b*h%a == 1 and x*t == M*a+h
    return (J*a+h*x)*b, (K*a+t)*b, a, b


class InverseTests(TestCase):
    def exact(self, args, n):
        with patch.object(Inverse,"reader",side_effect=AssertionError), \
                patch.object(Staggered,"layer",side_effect=AssertionError):
            upper, plan = bounds(*args)
            self.assertEqual((upper,plan.count),(n,n))
            self.assertTrue(verify(*args,n,plan))
            self.assertTrue(verify(*args,1,plan))
            self.assertFalse(verify(*args,n+1,plan))
            for bad in (replace(plan,lower=not plan.lower),
                        replace(plan,x=plan.x+1),replace(plan,h=1),
                        replace(plan,transpose=not plan.transpose),
                        replace(plan,lower=int(plan.lower)),object()):
                self.assertFalse(verify(*args,1,bad))
        for i in (0,n//2,n-1):
            self.assertTrue(verify_grids(*args,1,[plan.tile_at(i)]))
        for index in (-1,True,n):
            with self.assertRaises(IndexError):
                plan.tile_at(index)
        return plan

    def test_examples(self):
        for W,H,a,b,n in ((874,1012,13,46,1478),(874,1610,13,46,2353),
                          (198,198,7,18,311),(667,460,15,23,889),
                          (6003,5244,55,69,8295),(3596,6380,21,116,9418),
                          (15696,17222,29,218,42758),(41055,39270,31,357,145679)):
            for args in ((W,H,a,b),(11*H+7,11*W+4,11*b,11*a)):
                plan = self.exact(args,n)
                for count,yes in ((n,True),(n+1,False)):
                    self.assertEqual(classify(*args,count).result,"YES" if yes else "NO")
                    self.assertEqual(decide(*args,count),yes)
                if n == 889:
                    check(*args,n,(plan.tile_at(i) for i in range(n)))

    def test_middle_index(self):
        w = bounds(667,460,15,23)[1].reader()
        # With p=0 the middle entry can still equal the full value.
        self.assertEqual((2*w.q//w.s,w.q),(0,2))
        V = [w.stock(2,j+1)-w.stock(2,j)-2*w.d for j in range(2)]
        self.assertEqual(V,[2,0])

    def test_specific_return(self):
        args = 15696,17222,29,218
        p = self.exact(args,42758)
        w = p.reader()
        self.assertEqual(w.cut,4)
        self.assertEqual(w.layer(w.cut).total(True),6142)
        self.assertEqual(w.layer(w.cut+1).total(False),22749)
        box = p.tile_at(13772)
        self.assertEqual((box.x,box.y),(2614,4005))
        w = bounds(41055,39270,31,357)[1].reader()
        self.assertEqual(w.returns,2)
        for i,x,y in ((4,779,65),(6,454,97)):
            self.assertEqual(w.stock(i,1)-w.layer(i).offset,x)
            self.assertEqual(w.stock(i,1)-w.layer(i+1).offset,y)

    def test_long_side_remainder_one(self):
        args = (13650,26950,58,175)
        high,p = multiples.bounds(*args)
        self.assertEqual((high,p.count),(36242,36242))
        self.assertTrue(multiples.verify(*args,36242,p))
        self.assertFalse(multiples.verify(*args,36243,p))
        for n,yes in ((36242,True),(36243,False)):
            self.assertEqual(classify(*args,n).result,"YES" if yes else "NO")
            self.assertEqual(decide(*args,n),yes)

    def test_exact_domain(self):
        for a in range(5,17):
            for h in range(2,a):
                if gcd(h,a)>1:
                    continue
                b = a+pow(h,-1,a)
                for x in range(1,(a-1)//h+1):
                    for t in range(1,a-h*x+1):
                        m,e = divmod(x*t,a)
                        for K in (1,2):
                            W,H = (a+h*x)*b,(K*a+t)*b
                            n = W*H//(a*b)-int(m>K*e or x*(b*t%a)>e*b)
                            top,p = bounds(W,H,a,b)
                            self.assertEqual((top,p.count),(n,n))

    def test_large_stacks(self):
        z = 2**51+1
        M = z*(z-1)+1
        for K in (M-1,M):
            args = family(z,K,1,False)
            W,H,a,b = args
            p = self.exact(args,W*H//(a*b)-int(K<M))
            self.assertEqual(p.lower,K<M)
            self.assertGreater(p.reader().q,2**100)
        args = family(z,z,z,True)
        W,H,a,b = args
        plan = self.exact(args,W*H//(a*b))
        w = plan.reader()
        self.assertEqual(w.returns,z-1)
        for r in (1,z//2,z-1):
            i = w.q*((r*(z-1))*a//w.t+1)
            first = w.layer(i).total(True)
            end = w.layer(i+1).total(False)
            for idx in (first-1,first,(first+end)//2,end-1,end):
                with patch.object(Staggered,"_return",autospec=True,
                                  side_effect=Staggered._return) as called:
                    self.assertTrue(verify_grids(*args,1,[plan.tile_at(idx)]))
                self.assertEqual(called.call_count,int(first<=idx<end))

    def test_unresolved_or_off_domain(self):
        args = 992,1760,21,32
        high,p = bounds(*args)
        self.assertEqual((high,p.count),(2598,2597))
        self.assertFalse(verify(*args,2598,p))
        self.assertEqual(bounds(993,1760,21,32),(None,None))
        self.assertEqual(bounds(16,8,2,3),(None,None))
        with self.assertRaises(ValueError):
            bounds(True,1760,21,32)
