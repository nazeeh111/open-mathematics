"""Independent finite replays of the two-row bounds and integer optimizers."""
from bisect import bisect_right
from dataclasses import replace
from fractions import Fraction
from itertools import product
from math import ceil, gcd
from random import Random
import unittest
from unittest.mock import patch

from cyclic import verify_grids
from farey import (BandPlan, _bounds, _parameters, _round, _supports,
                   band_bounds, verify_bands)
from integer_strip import _floor_sum, maximize
from lattice_strip import feasible
from test_cyclic import can_place


def sample_upper(W,H,a,b):
    """Enumerate all single-row capacities and support intersections.

    Convolve h and h+1 rows. Only the endpoints where a maximum
    incidence count can change are needed for the vertical total Y.
    This avoids the optimized polygon and lattice algorithms.
    """
    h,t = divmod(H,b)
    q,m = W//b,W//a
    alpha,tail = divmod(t,a)
    P = [(i*b+tail)//a for i in range(h+1)]
    slopes = {Fraction(P[j]-P[i],j-i)
              for i in range(h) for j in range(i+1,h+1)}
    slopes.add(max(Fraction(P[i]+alpha,i+1) for i in range(h+1)))
    lines = []
    for z in slopes:
        k,p = z.denominator,z.numerator
        g = max((P[i]+alpha)*k-i*p for i in range(h+1))
        if 0<=g<=p:
            lines.append((g,p,k))
    costs = [m-(W-z*b)//a for z in range(q+1)]
    old = [0]
    for i in range(h+1):
        if i==h:
            low = old
        old = [min(costs[z]+old[v-z] for z in
                   range(max(0,v-len(old)+1),min(q,v)+1))
               for v in range(q*(i+1)+1)]
    trials = {h*m-v for v in low}
    trials.update((h+1)*m-v for v in old if v>=m)
    best = 0
    for Y in trials:
        u = bisect_right(old,(h+1)*m-Y)-1
        v = bisect_right(low,h*m-Y)-1
        best = max(best,Y+min((g*(u-v)+p*v)//k for g,p,k in lines))
    f = max(Fraction(P[i],i) for i in range(1,h+1))
    J = max(range(q+1),key=lambda j:f*j-costs[j])
    err = max(f*i-P[i] for i in range(h+1))
    loss = min(ceil(Fraction(m,b//a))-1,ceil((h+1)*(J*f-costs[J])),ceil(J*err))
    if J*(b%a)<=W%a:
        loss = min(loss,ceil(J*(f*h-P[h])))
    return min(best,W*H//(a*b)),loss


class IntegerTests(unittest.TestCase):
    def test_signed_envelopes(self):
        rng = Random(1717)
        for _ in range(200):
            a,b = rng.choices(range(-40,41),k=2)
            m,n = rng.randint(1,33),rng.randint(0,35)
            self.assertEqual(_floor_sum(n,a,b,m),sum((a*i+b)//m for i in range(n)))
            xmax,ymax,step = rng.randint(4,24),rng.randint(1,16),rng.randint(1,9)
            planes = [(rng.randint(-20,20),rng.randint(-20,20),
                       rng.randint(0,180),rng.randint(1,20)) for _ in range(8)]
            def value(x,y):
                return min((p*x+q*y+r)//d for p,q,r,d in planes)
            raw = max(value(x,y) for x in range(xmax+1)
                      for y in range(min(ymax,(xmax-x)//step)+1))
            z,x,y = maximize(planes,0,xmax,ymax,step,2000)
            self.assertEqual((z,value(x,y)),(raw,raw))
            self.assertTrue(0<=x<=xmax and 0<=y<=ymax and x+step*y<=xmax)

    def test_lattice(self):
        rng = Random(745)
        for j in range(80):
            rows = [(3*i,3*k,3*l,7) for i,k,l in product((-1,0,1),repeat=3)
                    if abs(i)+abs(k)+abs(l)==1]
            for _ in range(5):
                rows.append(tuple(rng.randint(-16,16) for _ in range(4)))
            if j%3==0:
                rows.append(tuple(-v for v in rows[-1]))
            def inside(z):
                return all(a*z[0]+b*z[1]+c*z[2]+d>=0 for a,b,c,d in rows)
            truth = any(inside(z) for z in product(range(-2,3),repeat=3))
            hit = feasible([[p] for p in rows])
            self.assertEqual(truth,hit is not None)
            if hit is not None:
                self.assertTrue(inside(hit))
        # Translation by a large lattice vector does not affect a thin section.
        for u in (0,2**530):
            rows = [(2,0,0,-2*u-1),(-2,0,0,2*u+1),(0,1,0,4),
                    (0,-1,0,4),(0,0,1,5),(0,0,-1,5)]
            self.assertIsNone(feasible([[p] for p in rows]))


class BandTests(unittest.TestCase):
    def test_unrounded_and_separate_floors(self):
        for W,H,a,b,val,expected in ((12284,3868,13,1025,733,False),
                                     (1533,945,19,68,80,True)):
            h = H//b
            hull = _parameters(W,H,a,b)[2]
            hit = _round(hull,h,W//b,W//a,H%b//a,b//a,_supports(H,a,b),val)
            self.assertEqual(hit is not None,expected)
            u,plan = _bounds(W,H,a,b,refine=False)
            self.assertEqual(u,h*(W//a)+val-int(not expected))
            self.assertTrue(verify_bands(W,H,a,b,plan.count,plan))

    def test_two_sample_bound(self):
        rng = Random(411)
        seen = 0
        for _ in range(480):
            a,b = sorted([rng.randint(2,20),rng.randint(3,80)])
            if gcd(a,b)!=1:
                continue
            W,H = rng.randint(b,14*b),rng.randint(b,10*b)
            u,plan = _bounds(W,H,a,b,refine=False)
            bound,loss = sample_upper(W,H,a,b)
            self.assertEqual(u,bound,(W,H,a,b))
            self.assertTrue(0<=u-plan.count<=loss)
            self.assertTrue(verify_bands(W,H,b,a,plan.count,plan))
            boxes = tuple(g for j in range(plan.slots) if (g:=plan.grid_at(j)))
            self.assertTrue(verify_grids(W,H,a,b,plan.count,boxes))
            self.assertEqual(sum(g.columns*g.rows for g in boxes),plan.count)
            seen += 1
        self.assertGreater(seen,220)

    def test_against_placements(self):
        for a,b in [(2,3),(3,4),(3,5),(4,5),(4,7)]:
            for W,H in product(range(b,11),repeat=2):
                u,x = band_bounds(W,H,a,b)
                self.assertTrue(can_place(W,H,a,b,x.count))
                self.assertFalse(can_place(W,H,a,b,u+1))

    def test_endpoint_and_types(self):
        z = BandPlan(6,6,2,3,((1,2,2),(0,0,1)))
        # The other inequalities allow a last stack that runs off the board.
        self.assertFalse(verify_bands(6,6,2,3,1,z))
        u,p = band_bounds(11,11,2,3)
        self.assertEqual((u,p.count),(20,20))
        args = 56,59,15,10,20
        self.assertTrue(verify_bands(*args,p))
        self.assertFalse(verify_bands(*args[:-1],21,p))
        for z in [replace(p,W=12),replace(p,b=4),replace(p,transpose=0),
                  replace(p,runs=()),replace(p,runs=((False,2,3),(0,0,1))),
                  replace(p,runs=((0,0,2),(1,1,1),(0,1,1))),
                  replace(p,runs=((1,1,4),)),replace(p,runs=((0,0,1),)*13)]:
            self.assertFalse(verify_bands(*args,z))
        for i in (-1,p.slots,True):
            with self.assertRaises(IndexError):
                p.grid_at(i)

    def test_exponential_layers(self):
        # A proper chain slope with large denominator and exact first edge.
        for j in (17,128,512):
            a = 2**j+1
            b = a+1
            h = a*(2**j+3)
            H = h*b+a
            W = (h+7)*b+1
            u,p = band_bounds(W,H,a,b)
            self.assertEqual(p.count,u)
            self.assertGreater(p.slots,2**(2*j))
            self.assertLessEqual(len(p.runs),12)
            with patch.object(BandPlan,"grid_at",side_effect=AssertionError):
                self.assertTrue(verify_bands(W,H,a,b,u,p))
                self.assertFalse(verify_bands(W,H,a,b,u+1,p))
                self.assertTrue(verify_bands(H,W,b,a,u,replace(p,transpose=True)))
            indices = [0,1,2,3,p.slots//2,p.slots-3,p.slots-2,p.slots-1]
            chosen = tuple(g for i in indices if (g:=p.grid_at(i)))
            self.assertTrue(verify_grids(W,H,a,b,1,chosen))


if __name__ == "__main__":
    unittest.main()
