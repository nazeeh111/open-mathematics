"""Check local staircase fillings, lifted powers, area and signed bounds."""
from math import gcd, isqrt
from random import Random
from types import SimpleNamespace
import unittest

from classify import classify
from cyclic import verify_grids
from groups import GroupPlan, drift_bound, drift_exclusion, grouped_threshold
from large import BUDGET
from panel_replay import replay, check_partition
from staircase import product_threshold


def family(k,m):
    b=k*k+1
    a=b-k
    p=a*b
    t=k*k//2
    W=m*p+(1+(t-1)*k*a)%p
    H=m*p+(1-(t-1)*(k*a-1))%p
    return W,H,a,b,(W*H-t)//p


def plan_for(args):
    W,H,a,b,n=args
    return GroupPlan(max(W,H),min(W,H),min(a,b),max(a,b))


class GroupTests(unittest.TestCase):
    def local_test(self,z,index):
        s=z.step(index)
        for step in (s,z.step(index,True),s.reflect(True),s.reflect(True).reflect()):
            self.assertTrue(step.valid(z.a,z.b))
            self.assertEqual((step.c,step.d),step.local.residues)
        g=s.local
        w,h=g.residues
        p=z.a*z.b
        board=SimpleNamespace(W=2*p+w,H=2*p+h,a=z.a,b=z.b,k=g.z.waste)
        grids=[g.grid_at(i) for i in range(3*g.z.T+1)]
        holes=[g.gap_at(i) for i in range(g.z.T)]
        n=check_partition(board,grids,holes)
        self.assertTrue(verify_grids(board.W,board.H,z.a,z.b,n,grids))

    def test_signs_and_runs(self):
        rng=Random(271)
        seen=set()
        for _ in range(800):
            a=rng.randint(5,74)
            b=rng.randint(a+1,112)
            if gcd(a,b)>1:
                continue
            R,T=rng.randint(1,a//3),rng.randint(1,a//3)
            if gcd(R,T)>1:
                continue
            d=rng.randint(1,(a//2)//max(R,T))
            e=rng.randint(1,(a//2)//max(R,T))
            sa,sb=rng.choice((-1,1)),rng.choice((-1,1))

            def crt(u,v):
                return sa*u%a+a*((sb*v-sa*u%a)*pow(a,-1,b)%b)

            p=a*b
            W,H=20*BUDGET*p+crt(d*R,d*T),BUDGET*p+crt(e*T,e*R)
            z=GroupPlan(W,H,a,b)
            prev=z.first
            total=0
            for j in range(z.count):
                s=z.step(j)
                seen.add((sa,sb,s.local.transpose))
                self.assertEqual(s.before,prev)
                prev=s.after
                self.local_test(z,j)
                total+=s.local.z.waste
            self.assertEqual((total,prev),(z.k,z.last))
        self.assertEqual(len(seen),8)

    def test_board_sweep(self):
        for W,H,a,b in [(226000000000677,11300000000449,10,113),
                        (874200000002593,43710000000821,47,93)]:
            z=GroupPlan(W,H,a,b)
            self.assertLess(z.count,z.expanded_count)
            out=replay(z)
            n=check_partition(z,out.grids,out.holes)
            self.assertEqual(n*a*b+z.k,W*H)
            self.assertEqual(len(out.holes),z.expanded_count)

    def test_signed_bound(self):
        for k in (4,8,25,100,1200,10000):
            W,H,a,b,n=family(k,2)
            t=k*k//2
            bound=drift_bound(W,H,a,b,n,1)
            self.assertGreaterEqual(2*bound,(t-1)*(k*a-1)-W)
            if k>=100:
                self.assertTrue(drift_exclusion(H,W,b,a,n))
                self.assertEqual(classify(W,H,a,b,n).result,"NO")
        with self.assertRaises(ValueError):
            drift_bound(311,301,13,15,480,1)
        self.assertFalse(drift_exclusion(24,41,5,7,28))

    def test_long_sequence(self):
        for k in (10**6,10**30,2**529):
            args=family(k,2*BUDGET*(isqrt(k)+1))
            W,H,a,b,n=args
            t=k*k//2
            self.assertFalse(product_threshold(W,H,a,b))
            self.assertTrue(grouped_threshold(W,H,a,b))
            self.assertEqual(classify(5*H+3,5*W,5*b,5*a,n).proof,
                             "grouped Euclidean dissection")
            z=plan_for(args)
            self.assertLessEqual(z.count*b,b+2*t*k)
            self.assertEqual(z.expanded_count,t)
            for i in (0,z.count//2,z.count-1):
                step=z.step(i)
                self.assertTrue(step.valid(a,b))
                self.assertTrue(z.step(i,True).valid(a,b))
                if i:
                    self.assertEqual(z.step(i-1).after,step.before)
                local=step.local
                self.assertEqual(local.gap_at(local.z.T-1)[2:],(1,1))
                self.assertGreater(local.grid_at(3*local.z.T).rows,0)
            with self.assertRaises(ValueError):
                replay(z)

    def test_signed_rejection_in_dispatcher(self):
        for k in (10000,10**30,2**276):
            W,H,a,b,n=family(k,5)
            ans=classify(W,H,a,b,n)
            self.assertEqual((ans.result,ans.proof),("NO","signed prefix differences"))
            self.assertGreater(drift_bound(W,H,a,b,n,1),n)


if __name__=="__main__":
    unittest.main()
