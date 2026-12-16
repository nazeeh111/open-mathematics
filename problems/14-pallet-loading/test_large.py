"""Symbolic checks, altered witnesses and full grid replay for selected boards."""
from dataclasses import replace
from math import isqrt
import unittest

from cyclic import footprint
from large import BUDGET, Plan, large_decide, separated_obstruction, x, y
from panel_replay import check_partition, replay


class LargeBoardTests(unittest.TestCase):
    def test_transitions_and_reflections(self):
        count = 0
        for a,b in [(2,3),(2,11),(3,5),(4,7)]:
            p = a*b
            for W in range(2*p,3*p):
                for H in range(p,2*p):
                    plan = Plan(W,H,a,b)
                    previous = x(W)+y(H)
                    area = 0
                    for j in range(plan.count):
                        step = plan.step(j)
                        self.assertEqual(step.before,previous)
                        self.assertTrue(step.valid(a,b))
                        self.assertTrue(plan.step(j,True).valid(a,b))
                        self.assertTrue(0 <= step.c < p and 0 <= step.d < p)
                        previous = step.after
                        area += step.c*step.d
                    self.assertEqual(previous,y(H)+x(W))
                    self.assertEqual(area,footprint(W,H,a,b))
                    count += 1
        self.assertEqual(count,6**2+22**2+15**2+28**2)

    def test_complete_partitions(self):
        # Includes a nonzero margin on alternate turns, several simultaneous
        # pieces, a zero-defect panel, and both relative orders of residues.
        visits = set()
        for a,b,z,r,t in [(2,3,1,5,1),(2,3,2,5,1),(2,3,1,0,0),
                          (3,5,1,3,4),(2,11,2,5,5),(2,11,1,7,4)]:
            p = a*b
            W,H = 100*BUDGET*p+r,z*BUDGET*p+t
            plan = Plan(W,H,a,b)
            output = replay(plan)
            visits.add(plan.panels)
            n = check_partition(plan,output.grids,output.holes)
            self.assertEqual(n*p+plan.k,W*H)
            self.assertTrue(large_decide(W,H,a,b,n))
            self.assertFalse(large_decide(W,H,a,b,n+1))
            self.assertTrue(large_decide(7*H+3,7*W+6,7*b,7*a,n))
            # Preserve the area to exercise geometry, not just counting.
            damaged = output.grids[:]
            damaged[0] = replace(damaged[0],x=-1)
            with self.assertRaises(ArithmeticError):
                check_partition(plan,damaged,output.holes)
        self.assertTrue({(1,3),(2,1),(2,3)} <= visits)

    def test_unexpanded(self):
        a = 2**510+1
        b = a+2
        p = a*b
        m = BUDGET*p
        # Both dimensions have the same residue in both projections.
        W = H = (isqrt(5*a)+1)*m + a//3
        plan=Plan(W,H,a,b)
        self.assertGreater(plan.count,2**500)
        for i in [0,1,plan.count//2,plan.count-1]:
            self.assertTrue(plan.step(i).valid(a,b))
        n = (W*H-plan.k)//p
        self.assertTrue(large_decide(W,H,a,b,n))
        self.assertFalse(large_decide(W,H,a,b,n+1))
        with self.assertRaises(ValueError):
            replay(plan)

    def test_lower_scale(self):
        for t in [20,36,100,2**128]:
            k=t*t
            a,b = 2*k+1,2*k+3
            p=a*b
            u=a*(b-1)//2
            side=t//10*p
            W=side+(1+(k-1)*u)%p
            H=side+(k+(1-k)*u)%p
            n=(W*H-k)//p
            self.assertEqual(W*H-n*p,k)
            self.assertEqual(footprint(W,H,a,b),k)
            self.assertTrue(separated_obstruction(W,H,a,b,n))
            with self.assertRaises(ValueError):
                large_decide(W,H,a,b,n)

    def test_outside(self):
        self.assertFalse(separated_obstruction(13,7,2,5,8))
        with self.assertRaises(ValueError):
            large_decide(13,7,2,5,8)
        with self.assertRaises(ValueError):
            large_decide(0,20,4,5,1)
        with self.assertRaises(ValueError):
            large_decide(6*BUDGET,6*BUDGET,2,3,2)


if __name__ == "__main__":
    unittest.main()
