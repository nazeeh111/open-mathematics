"""Independent arithmetic checks and full schedules in the original model."""
from dataclasses import replace
from math import gcd
import unittest
from unittest.mock import patch

from arc_schedule import Schedule, circle_grids
from classify import classify
from cyclic import bar_bound, verify_grids
from mixed_strip import Budget, SearchLimit
from sample_peaks import projection
from period import reduce_width
from turns import (_cover, _min_residue, _pure, arc_grids, bridge, circle, circle_upper,
                   exact_circle, last_grids, one_slot_core, verify_circle)


def board(a,ell,beta,m,s,F,D,q):
    b = 4*a**3+ell
    Q = 800*a**4+a+q
    return Q*b+s*D,(beta+m)*b+s*F,a,b


# Short side, residue, beta, m, sign, F, D, Q mod a
SAMPLES = (
    ("bridge", 5,2,1,3,1,4,9,2),
    ("bridge", 5,3,2,4,1,3,6,1),
    ("bridge", 7,2,2,5,1,4,8,1),
    ("bridge", 8,5,1,5,1,7,9,1),
    ("bridge", 13,4,2,10,1,12,14,1),
    ("perfect", 4,1,1,2,1,2,0,0),
    ("group", 4,1,1,2,1,2,0,1),
    ("group", 4,1,2,2,-1,2,1,1),
    ("wind", 4,1,1,2,1,2,1,0),
    ("wind", 4,1,1,2,1,2,1,2),
    ("wind", 4,1,1,2,1,2,4,0),
    ("mixed", 4,1,1,2,1,2,2,3),
    ("mixed", 4,3,1,2,-1,2,2,0),
    ("opposite", 4,1,1,2,1,2,255,3),
    ("opposite", 4,3,1,2,-1,2,256,0),
    ("split", 4,1,1,2,1,6,1,0),
    ("split", 4,1,1,2,-1,2,1,3),
    ("extra", 4,3,1,2,-1,2,1,0),
    ("extra", 4,3,1,2,-1,2,1,1),
    ("shorten", 4,1,4,0,1,0,0,0),
    ("shorten", 4,1,4,1,-1,1,1,0),
    ("convert", 4,1,5,0,1,0,0,1),
    ("convert", 4,1,5,1,-1,1,1,2),
    ("single", 7,2,2,4,-1,1,3,5),
    ("single", 7,2,2,4,-1,1,4,3),
    ("pair", 7,2,2,4,-1,1,14,0),
    ("single", 11,8,3,7,-1,1,5,1),
    ("pair", 11,7,2,5,-1,2,12,5),
    ("mixed", 6,1,1,3,1,3,9,3),
    ("mixed", 6,1,2,4,1,2,9,4),
    ("mixed", 5,4,2,4,-1,1,6,1),
    ("mixed", 8,7,2,7,-1,9,11,5),
    ("mixed", 7,3,2,6,-1,4,8,4),
    ("extra", 5,2,2,5,-1,5,1,0),
)


class TurnTests(unittest.TestCase):
    def test_family(self):
        for j in (0,1,2,10,2**510):
            w,h,n = 131+522*j,148,36+148*j
            for args in ((w,h,18,29),(9*h+7,9*w+6,9*29,9*18)):
                self.assertEqual(circle_upper(*args),n)
                gs = arc_grids(*args)
                self.assertTrue(verify_grids(*args,n,gs))
                self.assertFalse(verify_grids(*args,n+1,gs))
            if j>=2:
                self.assertTrue(projection(w,h,18,29,n+1).fits(20+90*j))
        self.assertEqual(classify(1175,148,18,29,333).proof,"intervals on a circle")
        self.assertEqual(classify(1175,148,18,29,332).result,"YES")
        for w in (130,132,1174,1176):
            self.assertIsNone(arc_grids(w,148,18,29))

    def test_pure_dp(self):
        for a in range(4,11):
            for b in range(a+1,2*a):
                if gcd(a,b)>1:
                    continue
                for beta in range(1,a):
                    for s in (-1,1):
                        dp = [0]
                        for i in range(1,a+1):
                            dp.append(min(dp[i-h]+(-s*h*b)%a
                                          for h in range(1,min(i,beta)+1)))
                        for m in range(beta+1,a+1):
                            score,q = _pure(s,b,a,beta,m)
                            self.assertEqual(score,dp[m])
                            self.assertTrue(0<q<=beta)

    def test_cover(self):
        for a in range(2,14):
            for b in range(a+1,2*a):
                if gcd(a,b)!=1:
                    continue
                for D in range(1,b):
                    exact = [i for i in range(1,a+1) if (D-i*b)%a==0]
                    pairs = [i+j for i in range(1,a+1) for j in range(1,a+1)
                             if (D-i*b)%a+(D-j*b)%a<=D]
                    x,y = _cover(D,b,a)
                    self.assertEqual(x+y,min(exact+pairs))
                    if y:
                        self.assertLessEqual((D-x*b)%a+(D-y*b)%a,D)
                    else:
                        self.assertEqual((D-x*b)%a,0)

    def test_two_directions(self):
        for a in range(4,12):
            for ell in range(1,a):
                for start,end in ((0,a-1),(1,a//2)):
                    for s in (1,-1):
                        for D in (0,2,5):
                            p,t,F = s*ell,s*D,a//4
                            val = min((F*i+(p*i+t)%a,i) for i in range(start,end+1))
                            self.assertEqual(_min_residue(p,t,a,start,end,F),val)

    def test_explicit(self):
        for k,(kind,*params) in enumerate(SAMPLES):
            w,h,a,b = board(*params)
            args = (w,h,a,b) if k%2 else (3*h+1,3*w+2,3*b,3*a)
            plan = circle(*args)
            self.assertEqual(plan.kind,kind,params)
            self.assertIn(plan.upper-plan.lower,(0,1))
            self.assertTrue(verify_circle(*args,plan.lower,plan))
            self.assertFalse(verify_circle(*args,plan.lower+1,plan))
            gs = circle_grids(*args)
            self.assertEqual(sum(t.rows*t.columns for t in gs),plan.lower)
            self.assertTrue(verify_grids(*args,plan.lower,gs))
            self.assertLessEqual(plan.upper,(w*h-bar_bound(w,h,b))//(a*b))
            if plan.lower==plan.upper:
                self.assertEqual(plan.lower,exact_circle(*args,Budget(0,0)))

    def test_tied_minima(self):
        # v=2 pays one extra shift. v=3 has zero shift and needs a test.
        args = board(7,2,2,4,-1,1,5,3)
        p = circle(*args)
        self.assertEqual((p.kind,p.index,p.minimum,p.error),("single",2,3,3))
        self.assertEqual(p.lower,p.upper)
        z = circle_grids(*args)
        self.assertTrue(verify_grids(*args,p.upper,z))
        self.assertEqual(p.upper,(args[0]*args[1]-5)//(7*args[3]))
        args = 8000004*4003-10,6*4003-2,10,4003
        p = circle(*args)
        self.assertEqual((p.minimum,p.error,p.upper-p.lower),(4,4,0))
        circle_grids(*args)

    def test_opposite_tie(self):
        args = 252000501,2523,5,504
        plan = circle(*args)
        self.assertEqual((plan.kind,plan.lower,plan.upper),
                         ("opposite",252300501,252300501))
        self.assertEqual(exact_circle(*args,Budget(0,0)),252300501)
        circle_grids(*args)

    def test_larger_opposite_tie(self):
        args = 52634366,1290,4,257
        c = circle(*args)
        self.assertEqual((c.kind,c.error,c.upper-c.lower),("opposite",0,0))
        self.assertEqual(exact_circle(*args,Budget(0,0)),c.upper)
        circle_grids(*args)

    def test_minimizing_phases(self):
        for args,kind,n in (
            ((251500505,2516,5,503),"wind",251600505),
            ((5763794945382,(7+10)*37046+1,21,37046),"mixed",None),
            ((2637266640,6869,7,1373),"mixed",None),
        ):
            c = circle(*args)
            self.assertEqual((c.kind,c.upper-c.lower),(kind,0))
            if n:
                self.assertEqual(c.upper,n)
            self.assertEqual(c.upper,exact_circle(*args,Budget(0,0)))
            layout = circle_grids(*args,max_slots=50000)
            self.assertTrue(verify_grids(*args,c.upper,layout))

    def test_direct_finish(self):
        args = board(4,1,1,2,-1,2,1,3)
        p = circle(*args)
        self.assertEqual((p.kind,p.upper-p.lower,p.error),("split",0,0))
        circle_grids(*args)
        args = board(4,1,5,1,-1,1,1,2)
        p = circle(*args)
        self.assertEqual((p.kind,p.upper-p.lower,p.error),("convert",0,0))
        circle_grids(*args)

    def test_capped(self):
        args = board(7,2,2,4,-1,1,4,3)
        c = circle(*args)
        self.assertEqual(c.upper,c.lower+1)
        with self.assertRaises(SearchLimit):
            exact_circle(*args,Budget(0,0))
        with self.assertRaises(SearchLimit):
            circle_grids(*args,max_slots=2)
        with self.assertRaises(ValueError):
            exact_circle(10,8,2,3)
        _,h,a,b = args
        self.assertIsNone(circle(800*a**4*b-1,h,a,b))

    def test_last_grids(self):
        W,H,u,v = 251003017,3515,5,502
        for args in ((W,H,u,v),(3*H+2,3*W+1,3*v,3*u)):
            c = circle(*args)
            self.assertEqual((c.lower,c.upper),(351504224,351504225))
            with self.assertRaises(SearchLimit):
                last_grids(*args,Budget(0,0))
            gs = last_grids(*args)
            self.assertTrue(verify_grids(*args,c.upper,gs))
            self.assertFalse(verify_grids(*args,c.upper+1,gs))
        with self.assertRaises(ValueError):
            last_grids(251500505,2516,5,503)

    def test_indexing(self):
        a = 2**521+1
        b = 4*a**3+1
        m = (a-1)//2
        h,w = 2*m*b+a-m,800*a**4*b+1
        args = w,h,a,b
        p = circle(*args)
        self.assertEqual(p.error,a-1)
        self.assertEqual(p.lower,(w*h-(a-m)-(a-1)*b)//(a*b))
        with patch("arc_schedule.Schedule.grid_at",side_effect=AssertionError):
            self.assertTrue(verify_circle(*args,p.upper,p))
        s = Schedule(*args)
        self.assertGreater(s.moves,2**1041)
        for i in (0,1,s.moves//2,s.moves-2,s.moves-1):
            parts = s.parts(i)
            self.assertGreater(parts,2**519)
            for j in (0,1,parts//2,parts-1):
                n = s.runs(i,j)
                for k in {0,n//2,n-1}:
                    grid = s.grid_at(i,j,k)
                    if grid is not None:
                        self.assertTrue(verify_grids(*args,1,(grid,)))
        for arg in [(-1,0,0),(True,0,0),(0,0,False),(0,s.parts(0),0),
                    (s.moves+1,0,0),(0,0,s.runs(0,0))]:
            with self.assertRaises(IndexError):
                s.grid_at(*arg)

    def test_repeated_mixed(self):
        # Both blocks of the mixed partition are exponentially long.
        a = 2**521+1
        n,q = (a+1)//2,(a-1)//2
        args = board(a,a-1,1,a,-1,a*(q-1),a+3,0)
        c = circle(*args)
        self.assertEqual((c.minimum,c.kind,c.copies,c.span),(n,"mixed",n,q))
        with patch("arc_schedule.Schedule.grid_at",side_effect=AssertionError):
            self.assertTrue(verify_circle(*args,c.lower,c))
        s = Schedule(*args)
        self.assertGreaterEqual(s.moves,a)
        for i in (0,n-1,n,n+1,q-1,q,a-1,s.moves-1):
            for j in range(s.parts(i)):
                for r in range(s.runs(i,j)):
                    g = s.grid_at(i,j,r)
                    if g is not None:
                        self.assertTrue(verify_grids(*args,1,(g,)))

    def test_height_classes(self):
        for a in range(4,11):
            for ell in range(1,a):
                if gcd(a,ell)!=1:
                    continue
                for beta in range(1,a):
                    for m in range(beta+1,a+1):
                        for s in (-1,1):
                            if not (m<=beta+1 or s<0 and m==beta+2 and beta>=2
                                    or 2*beta>=a-2):
                                continue
                            F = (-s*m*ell)%a or a
                            if m==a and s>0:
                                continue
                            for D in (a-1,a+1):
                                args = board(a,ell,beta,m,s,F,D,1)
                                self.assertIsNotNone(circle(*args),args)

    def test_alternate_bridge(self):
        args = 6714179604,20499,8,2049
        c = circle(*args)
        self.assertEqual((c.lower,c.upper),(8396410913,8396410914))
        p = bridge(*args,2,3,2)
        self.assertEqual(p.lower,c.upper)
        self.assertTrue(verify_circle(*args,c.upper,p))
        self.assertFalse(verify_circle(*args,c.upper+1,p))
        self.assertIsNone(bridge(*args,2,3,3))
        self.assertIsNone(bridge(*args,True,3,2))
        gs = circle_grids(*args,plan=p)
        self.assertTrue(verify_grids(*args,c.upper,gs))
        for bad in (replace(p,copies=3),replace(p,index=5),replace(p,span=1),
                    replace(p,lower=p.upper+1),replace(p,span=False),replace(p,H=1)):
            self.assertFalse(verify_circle(*args,c.upper,bad))
            with self.assertRaises(ValueError):
                Schedule(*args,plan=bad)

    def test_many_returns(self):
        a = 2**257+1
        q = (a-1)//2
        n = (a-1)//4
        # b=1 mod a. Indices k=z=1, costs a-1 and 1.
        args = board(a,1,1,q+n,1,q*(a-1)-n,2*a-1,1)
        c = circle(*args)
        self.assertEqual((c.kind,c.index,c.copies,c.span),("bridge",1,q,1))
        self.assertTrue(verify_circle(*args,c.lower,c))
        s = Schedule(*args)
        for i in (0,1,q//2,q//2+1,q//2+n,q//2+n+1,q+n,q+n+1):
            for j in range(s.parts(i)):
                for r in range(s.runs(i,j)):
                    g = s.grid_at(i,j,r)
                    if g is not None:
                        self.assertTrue(verify_grids(*args,1,(g,)))

    def test_spoofing(self):
        args = board(4,3,1,2,-1,2,1,0)
        c = circle(*args)
        for bad in (replace(c,H=c.H+1),replace(c,index=True),replace(c,index=5),
                    replace(c,beta=True),replace(c,kind="group"),
                    replace(c,minimum=0),replace(c,lower=c.lower+1),None):
            self.assertFalse(verify_circle(*args,c.lower,bad))

    def test_slot_kernel(self):
        W,H,a,b = 10**66,41,7,9
        z = one_slot_core(W,H,a,b)
        self.assertEqual(z,reduce_width(W,H,a,b))
        self.assertEqual(z.tile_credit*a*b,(W-z.width)*H)
        b = 10**120+1
        H = 4*b+(-b)%7
        z = one_slot_core(20*b,H,a,b)
        self.assertEqual((z.width,z.tile_credit),(20*b,0))
        for args in ((W,46,7,9),(W,41,6,9),(5,41,7,9)):
            with self.assertRaises(ValueError):
                one_slot_core(*args)


if __name__=="__main__":
    unittest.main()
