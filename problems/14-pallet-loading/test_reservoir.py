import unittest
from dataclasses import replace
from random import Random

from classify import classify
from cyclic import footprint
from large import BUDGET, x, y
from panel_replay import check_partition, replay
from reservoir import EXTENDED, ReservoirPlan, stock_bounds, options


class ResourceTests(unittest.TestCase):
    def check_words(self,z):
        previous=x(z.W)+y(z.H)
        area=0
        for i in range(z.count):
            t=z.step(i)
            self.assertEqual(t.before,previous)
            for s in [t,z.step(i,True)]:
                self.assertTrue(s.valid(z.a,z.b,z.state_limit,z.conjugator_limit))
            previous=t.after
            area+=t.c*t.d
        self.assertEqual(previous,y(z.H)+x(z.W))
        self.assertEqual(area,z.k)
        self.assertLessEqual(z.spent,82*z.a)
        self.assertLessEqual(z.count,z.spec.length(z.a))

    def test_various_reservations(self):
        types=set()
        # Both ordinary products can leave reusable columns. Include a
        # one-high column forcing splits of almost every vertical pair.
        for a,b,r,s in [(2,3,5,1),(5,8,9,7),(7,4103,4023,1),(13,5000,12,1656),
                        (8,659,3954,4),(21,52235,5851148,3736750),
                        (25,3126,534,895),(3,251,752,752)]:
            p=a*b
            W,H=55*EXTENDED*p+r,7*EXTENDED*p+s
            for spec in options(W,H,a,b):
                types.add((spec.source,spec.transpose,spec.rotate_extra))
                self.check_words(ReservoirPlan(W,H,a,b,spec))
        self.assertTrue({(-1,False,False),(0,False,False),(0,True,False),
                         (1,False,False),(1,False,True)}<=types,types)

    def test_geometric_replay(self):
        for a,b,r,s in [(2,173,1,1),(8,659,3954,4),(3,251,752,752)]:
            p=a*b
            W,H=1700*EXTENDED*p+r,2*EXTENDED*p+s
            z=ReservoirPlan(W,H,a,b)
            self.check_words(z)
            out=replay(z,300)
            count=check_partition(z,out.grids,out.holes)
            self.assertEqual(count*p+z.k,W*H)
            self.assertEqual(len(out.holes),z.count)

    def test_euclidean_arithmetic(self):
        rng=Random(5514)
        for bits in (2,3,4,10,35,60,113,257):
            for extra in (1,2**(bits+9)+1):
                a=2**bits
                b=a+extra
                p=a*b
                W,H=10*p+rng.randrange(p),5*p+rng.randrange(p)
                spec=list(options(W,H,a,b))[-1]
                self.check_words(ReservoirPlan(W,H,a,b,spec))

    def test_bound_without_compilation(self):
        # Exponentially far below the original general area threshold.
        a=2**512
        b=512*a+1
        p=a*b
        W,H=1024*EXTENDED*p+100*a+1,1024*EXTENDED*p+150*a+3
        self.assertLess(W*H,5*a*(BUDGET*p)**2)
        w=(W*H-footprint(W,H,a,b))//p
        low,high,res=stock_bounds(5*W+1,5*H+3,5*b,5*a,w)
        self.assertEqual((low,high),(w,w))
        self.assertEqual(res.extra(a,b),0)
        self.assertEqual(classify(W,H,a,b,w).proof,"logarithmic-area bound")
        W,H=1024*EXTENDED*p+1,1024*EXTENDED*p+1
        w=(W*H-1)//p
        low,high,res=stock_bounds(W,H,a,b,w-1)
        self.assertEqual((low,high),(w-1,w))
        self.assertEqual(res.extra(a,b),1)
        self.assertEqual(classify(W,H,a,b,w-1).result,"YES")
        self.assertIsNone(stock_bounds(30*p,30*p,a,b,1))

    def test_invalid(self):
        a,b=7,4103
        spec=list(options(4023,1,a,b))[0]
        with self.assertRaises(ValueError):
            ReservoirPlan(4023,1,a,b,spec,limit=3)
        with self.assertRaises(ValueError):
            ReservoirPlan(4023,1,a,b,replace(spec,V=0))
        with self.assertRaises(ValueError):
            ReservoirPlan(67,12,6,12)


if __name__=="__main__":
    unittest.main()
