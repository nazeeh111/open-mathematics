"""Independent geometry, residue-word and arithmetic replays."""
from random import Random
import unittest

from classify import classify
from cyclic import footprint
from large import x,y
from one_tile import SIDE, _closest, last_tile, necessary, phase_exclusion, sharp_input
from paired import Matched,PairPlan
from panel_replay import check_partition,replay
from test_cyclic import can_place


def check_boxes(test,rects,parts):
    # A second reading of each issued piece, without its word, parent
    # subdivision process or any of the dissection's work columns.
    for j,(w,h) in enumerate(rects):
        group=[p for p in parts if p.parent==j]
        total=0
        events=[]
        for i,p in enumerate(group):
            test.assertTrue(0<=p.left<p.left+p.w<=w)
            test.assertTrue(0<=p.bottom<p.bottom+p.h<=h)
            total+=p.w*p.h
            events.append((p.left,1,p.bottom,p.bottom+p.h,i))
            events.append((p.left+p.w,0,p.bottom,p.bottom+p.h,i))
        test.assertEqual(total,w*h)
        live={}
        for _,start,lo,hi,i in sorted(events):
            if start:
                test.assertTrue(all(end<=lo or hi<=begin for begin,end in live.values()))
                live[i]=lo,hi
            else:
                test.assertEqual(live.pop(i),(lo,hi))
        test.assertFalse(live)


class MatchTests(unittest.TestCase):
    def test_transfers(self):
        cases=[([(137,172)],[(172,137)]),([(17,13),(12,19)],[(449,1)]),
               ([(9,2),(11,5)],[(2,14),(3,15)]),
               ([(733,1409),(601,594)],[(1409,733),(594,601)]),
               ([(5,19)],[(5,19)]), ([(1,1)],[(1,1)]),
               ([(2**70+1,2**68+13)],[(2**68+13,2**70+1)])]
        for left,right in cases:
            z=Matched(left,right)
            check_boxes(self,left,[p for p,q in z.pairs])
            check_boxes(self,right,[q for p,q in z.pairs])
            self.assertTrue(all((p.w,p.h)==(q.w,q.h) for p,q in z.pairs))
        for left,right in [([],[]), ([(1,2)],[(1,1)]),
                           ([(2,-1)],[(2,-1)]), ([(1,0)],[(0,1)])]:
            with self.assertRaises(ValueError):
                Matched(left,right)
        with self.assertRaises(ValueError):
            Matched([(2**800,1)],[(1,2**800)])

    def test_modular_layout(self):
        rng=Random(15847)
        modes=set()
        for a,b in [(2,5),(3,7),(5,11),(16,125),(127,128),(513,592),(2025,2026)]:
            p=a*b
            for k in range(2):
                W,H=5*p+rng.randrange(p),3*p+rng.randrange(p)
                waste=footprint(W,H,a,b)+k*p
                if not waste:
                    continue
                z=PairPlan(W,H,a,b,waste)
                modes.add(min(z.cuts.cell)>1)
                if z.transpose:
                    w,h=H,W
                else:
                    w,h=W,H
                for i,m in enumerate([a,b]):
                    r,s=w%m,h%m
                    if r+s>m:
                        r,s=m-r,m-s
                    check_boxes(self,[(r,s),(m,(waste-r*s)//m)],
                                [pair[i] for pair in z.cuts.pairs])
                prev=x(W)+y(H)
                area=0
                for i in range(z.count):
                    t=z.step(i)
                    self.assertEqual(prev,t.before)
                    self.assertTrue(t.valid(a,b,z.state_limit,z.conjugator_limit))
                    self.assertTrue(z.step(i,True).valid(a,b,z.state_limit,z.conjugator_limit))
                    prev=t.after
                    area+=t.c*t.d
                self.assertEqual(area,waste)
                self.assertEqual(prev,y(H)+x(W))
        self.assertEqual(modes,{False,True})

    def test_actual_panels(self):
        for a,b,r,s in [(2,5,7,9),(3,7,10,5)]:
            p=a*b
            base=PairPlan.scale*p
            W,H=60*base+r,2*base+s
            plan=PairPlan(W,H,a,b,footprint(W,H,a,b)+p)
            out=replay(plan)
            n=check_partition(plan,out.grids,out.holes)
            self.assertEqual(n*p+plan.k,W*H)
            self.assertEqual(len(out.holes),plan.count)


class WasteTests(unittest.TestCase):
    def test_threshold(self):
        a=2**400
        b=2*a-1
        p=a*b
        W,H=25*SIDE*p+p//3,25*SIDE*p+p//5
        # Pick a nonzero loss by an area congruence and consider the next count.
        n=(W*H-footprint(W,H,a,b))//p-1
        self.assertIs(last_tile(W,H,a,b,n),True)
        self.assertEqual(classify(7*H+3,7*W+2,7*b,7*a,n).proof,"one-tile theorem")
        self.assertIs(last_tile(W,H,a,b,W*H//p+1),False)
        self.assertIs(last_tile(p,p,a,b,p),None)

    def test_separation_family(self):
        self.assertEqual(sharp_input(1600,1),(110186815,94806811,6401,6405,254801633))
        for k,d in [(1600,1),(1664,2),(5000,271),(10**55,2**150),(2**2048,2**222)]:
            W,H,a,b,n=sharp_input(k,d)
            args=W,H,a,b,n
            self.assertEqual(footprint(W,H,a,b),k*d*d)
            self.assertTrue(W*H-n*a*b==k*d*d<a*b)
            self.assertFalse(necessary(*args,2*d))
            self.assertTrue(phase_exclusion(*args))
            self.assertTrue(phase_exclusion(H,W,b,a,n))
            self.assertEqual(classify(*args).result,"NO")
            self.assertTrue(classify(*args).proof in
                            {"separated phases","separated column classes"})
            if k>10**50:
                self.assertIs(last_tile(W,H,a,b,n-1),True)
                self.assertEqual(classify(W,H,a,b,n-1).result,"YES")
        with self.assertRaises(ValueError):
            necessary(38,37,8,7,25,1)

    def test_floor_search(self):
        for a in range(2,20):
            for b in range(1,a):
                D=lambda i:min(b*i%a,-b*i%a)
                for l in range(1,7):
                    for r in range(l,l+6):
                        self.assertEqual(_closest(a,b,l,r),min(map(D,range(l,r+1))))
        for a,b in [(3,4),(4,5),(3,7),(7,4),(5,8),(8,9)]:
            for r in range(1,a):
                for s in range(1,a-r):
                    for u in range(r+1,b):
                        v,rem=divmod(r*s,u)
                        if rem or v+u>=b:
                            continue
                        p=a*b
                        W=r+a*((u-r)*pow(a,-1,b)%b)
                        H=s+a*((v-s)*pow(a,-1,b)%b)
                        n=(W*H-r*s)//p
                        if n<1:
                            continue
                        for lag in range(r,u):
                            D=min(min(z*pow(b,-1,a)%a,-z*pow(b,-1,a)%a)
                                  for z in range(lag-r+1,lag+r))
                            T=((u-1)//lag)*v*D
                            ok=any(T*min(z*pow(a,-1,b)%b,-z*pow(a,-1,b)%b)<=n*z
                                   for z in range(1,v+1))
                            self.assertEqual(necessary(W,H,a,b,n,lag),ok)
                            if not ok and W*H<=100:
                                self.assertFalse(can_place(W,H,a,b,n))


if __name__=="__main__":
    unittest.main()
