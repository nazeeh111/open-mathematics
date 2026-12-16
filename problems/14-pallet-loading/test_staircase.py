import unittest
from dataclasses import replace
from math import gcd
from itertools import product

from classify import classify
from cyclic import footprint, verify_grids, representations
from large import BUDGET, x, y
from panel_replay import check_partition, replay as panels
from staircase import (ProductPlan, families, minimum_board, staircase, verify_stair)
from bands import Bands
from test_cyclic import replay
from test_crossing import replay_by_row
from unequal import Schedule, Unequal, unequal, verify_unequal


def flat(table):
    """Expand only a small table, never in the production verifier."""
    if table.m*table.beta>2500:
        raise ValueError("diagnostic replay limit")
    result=list(table.full_strips())
    for i in range(table.m+1):
        for j in range(table.beta+1):
            for kind in "AB":
                if i if kind=="A" else j:
                    g=table.segment(kind,i,j)
                    if g:
                        result.append(g)
    return result


class StairTests(unittest.TestCase):
    def test_both_shortened(self):
        args=68,67,7,5,130
        z=staircase(*args)
        self.assertEqual((z.base,z.height),(103,102))
        self.assertEqual(minimum_board(z),(68,67))
        self.assertTrue(verify_stair(*args,z))
        for Z in (68,67):
            self.assertGreater(representations(Z,7,5),1)
        self.assertTrue(verify_stair(2*68+1,2*67+1,10,14,130,z))
        self.assertFalse(verify_stair(68,67,7,5,131,z))
        self.assertFalse(verify_stair(68,67,7,5,1,z,(33,67)))
        self.assertFalse(verify_stair(*args,replace(z,M=True)))
        gs=[f.get(i) for f in families(z,68,67) for i in range(f.count)]
        self.assertEqual(len(gs),10)
        self.assertEqual(len(replay(self,*args,gs)),6)
        self.assertEqual(classify(*args).proof,"two-dimensional staircase")

    def test_stair_replay(self):
        savings=set()
        for a,b in product(range(2,10),repeat=2):
            if gcd(a,b)>1:
                continue
            p=a*b
            for r,t in product(range(1,min(a,b)),repeat=2):
                if gcd(r,t)>1:
                    continue
                for e in {1,min((a-1)//t,(b-1)//r)}:
                    M=a*(e*pow(a,-1,b)%b)
                    z=Bands(a,b,r,t,1,M,M-e)
                    w,h=minimum_board(z)
                    savings.add((w<z.base,h<z.height))
                    for W,H in [(w,h),(w+p,h),(w,h+p)]:
                        n=(W*H-z.waste)//p
                        gs=[f.get(i) for f in families(z,W,H) for i in range(f.count)]
                        self.assertTrue(verify_grids(W,H,a,b,n,gs))
                        self.assertEqual(n,sum(g.columns*g.rows for g in gs))
        self.assertEqual(len(savings),4)
        # A single quotient can have exponentially many subtractions.
        a=2**1024+1
        z=Bands(a,a-1,a-2,1,1,a,a-1)
        W,H=minimum_board(z)
        runs=list(families(z,W,H))
        self.assertEqual(len(runs),7)
        self.assertTrue(verify_stair(W,H,a,a-1,(W*H-z.waste)//(a*(a-1)),z))
        for f in runs:
            self.assertTrue(verify_grids(W,H,a,a-1,1,[f.get(f.count-1)]))

    def test_euclidean_product_words(self):
        count=0
        for a,b in [(3,4),(4,7),(7,10),(9,11)]:
            p=a*b
            for W,H in product(range(3*p,4*p),range(p,2*p)):
                try:
                    plan=ProductPlan(W,H,a,b)
                except ValueError:
                    continue
                previous=x(W)+y(H)
                area=0
                for i in range(plan.count):
                    t=plan.step(i)
                    self.assertEqual(t.before,previous)
                    self.assertTrue(t.valid(a,b) and plan.step(i,True).valid(a,b))
                    area+=t.c*t.d
                    previous=t.after
                self.assertEqual(previous,y(H)+x(W))
                self.assertEqual(area,footprint(W,H,a,b))
                count+=1
        self.assertGreater(count,100)
        a,b=5,7
        W,H=6*BUDGET*35+22,BUDGET*35+13
        plan=ProductPlan(W,H,a,b)
        self.assertEqual(plan.count,2)
        out=panels(plan)
        n=check_partition(plan,out.grids,out.holes)
        self.assertEqual(n*a*b+6,W*H)


class UnequalTests(unittest.TestCase):
    def test_small_tables(self):
        modes=set()
        for a,b in [(2,5),(3,7),(4,15),(5,8),(6,29),(7,20)]:
            p=a*b
            for u in range(1,4*b,3):
                for beta in range(1,5):
                    H=u*a+beta*b
                    for sign in [-1,1]:
                        for D in (1,b//2,b,b+3):
                            W=17*p+sign*D
                            z=Unequal(u*a,D,sign)
                            try:
                                t=Schedule(W,H,a,b,z)
                            except ValueError:
                                continue
                            modes.add((t.fast,sign))
                            n=(W*H-t.loss)//p
                            gs=flat(t)
                            self.assertTrue(verify_unequal(W,H,a,b,n,z))
                            self.assertTrue(verify_grids(W,H,a,b,n,gs))
                            self.assertEqual(sum(g.columns*g.rows for g in gs),n)
                            self.assertEqual(W*H-n*p,t.loss)
                            self.assertTrue(verify_unequal(3*H+2,3*W+1,3*b,3*a,n,
                                                           replace(z,transpose=True)))
        self.assertEqual(len(modes),4)

    def test_threshold(self):
        for a,b in [(3,175),(7,713),(64,50003),(2**512,2**1031+1)]:
            for s in (1,-1):
                W,H=35*a*b+s*17*a,8*a*b+s*3*a*a
                K=footprint(W,H,a,b)
                n=(W*H-K)//(a*b)
                U=a*b+a*(H*pow(a,-1,b)%b)
                z=Unequal(U,17*a,s,H//(a*b)-3)
                t=Schedule(W,H,a,b,z)
                self.assertTrue(t.ranks<=19 and t.loss==K)
                self.assertTrue(verify_unequal(W,H,b,a,n,z))
                self.assertFalse(verify_unequal(W,H,b,a,n+1,z))
                self.assertFalse(verify_unequal(W,H,b,a,n,replace(z,sign=True)))
                self.assertTrue(verify_unequal(W,H,b,a,n,unequal(W,H,a,b,n)))
                self.assertEqual(classify(W,H,a,b,n).result,"YES")
                for kind,i,j in [("A",1,0),("A",t.m,t.beta),("B",t.m,1)]:
                    g=t.segment(kind,i,j)
                    if g:
                        self.assertTrue(verify_grids(W,H,a,b,1,[g]))
                if a<=7:
                    gs=flat(t)
                    self.assertTrue(verify_grids(W,H,a,b,n,gs))
                    self.assertEqual(n,sum(g.columns*g.rows for g in gs))

    def test_direct_low_product(self):
        a,b,W,H=2,269,80971,537
        z=Unequal(268,267,-1)
        t=Schedule(W,H,a,b,z)
        self.assertEqual(t.loss,267)
        args=W,H,a,b,80820
        self.assertTrue(verify_unequal(*args,z))
        self.assertTrue(verify_grids(*args,flat(t)))
        for sign in [-1,1]:
            for W in range(145,167):
                args=W,37,3,11
                v=Unequal(15,sign*W%11+11,sign)
                try:
                    t=Schedule(*args,v)
                except ValueError:
                    continue
                n=(37*W-t.loss)//33
                self.assertEqual(replay_by_row(self,*args,n,flat(t)),t.loss)


if __name__=="__main__":
    unittest.main()
