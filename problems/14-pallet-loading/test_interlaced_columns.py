"""Finite checks of the arithmetic, recovery of both input orders and grid access."""
from dataclasses import replace
from math import gcd
import unittest

from audit_turns import check
from cyclic import Grid, verify_grids
from interlaced_columns import Schedule, bounds, verify, _minimum, _groups, _missing


def family(r,wide,*,many=False,padding=0,periods=0):
    if r<2 or (many and r<4):
        raise ValueError("family index out of range")
    beta,tau=(r-2,r*r+1) if many else (1,r*r)
    a=(beta+1)*tau+1
    d=a//r if many else 1
    b=(r+1+padding)*a+tau
    F=tau+r+1
    m=(r+1)*beta+r
    H=(m+beta)*b+F
    T=2*r+1
    Q=(((4*T+4)*T+2)*a+(-2*d*pow(b,-1,a)%a)) if many else 4*(r+1)
    Q+=periods*a
    h=r-1+int(wide)
    W=Q*b+h*a+d
    N,rem=divmod(W*H-(h*a+d)*F,a*b)
    assert not rem
    return (W,H,a,b),N-int(not wide)


def boxes(schedule):
    for i in range(schedule.frames):
        for j in range(schedule.parts(i)):
            for r in range(schedule.runs(i,j)):
                g=schedule.grid_at(i,j,r)
                if g is not None:
                    yield g


class InterlacedTests(unittest.TestCase):
    def test_example(self):
        for W,N,G in ((382,263,3),(391,270,20)):
            args=W,193,9,31
            upper,plan=bounds(*args)
            self.assertEqual((upper,plan.count),(N,N))
            s=Schedule(*args,plan=plan)
            grids=tuple(boxes(s))
            self.assertEqual(len(grids),G)
            self.assertTrue(verify_grids(*args,N,grids))
            self.assertFalse(verify_grids(*args,N+1,grids))
            self.assertTrue(verify(*args,N,plan))
            self.assertFalse(verify(*args,N+1,plan))

    def test_nearby_probes(self):
        # Narrow ordinary range, including empty interiors of X.
        for args,expected in (((12,17,4,5),9),((68,31,7,10),29),((233,87,10,17),118)):
            upper,plan=bounds(*args)
            self.assertEqual((plan.count,upper),(expected,expected))
            check(*args,expected,list(boxes(Schedule(*args))))
        args=14,13,3,4
        upper,plan=bounds(*args)
        self.assertEqual((plan.count,upper),(13,14))
        self.assertFalse(verify(*args,14,plan))
        witness=[Grid(0,0,4,3,2,4),Grid(8,0,3,4,2,3)]
        self.assertTrue(verify_grids(*args,14,witness))
        self.assertFalse(verify_grids(*args,15,witness))
        # Overlapping ordinary ranges with 2e = a - delta.
        for args,expected in (((261,181,11,16),267),((836,562,15,37),845)):
            upper,plan=bounds(*args)
            self.assertEqual(upper,expected)
            self.assertEqual(plan.board.upper,expected+1)
            self.assertEqual(2*plan.board.excess,plan.board.a-plan.board.delta)

    def test_small_excess(self):
        args=134,43,10,13
        upper,plan=bounds(*args)
        self.assertEqual((plan.count,upper,plan.board.upper),(43,43,44))
        self.assertEqual(plan.board.excess,2)
        check(*args,43,list(boxes(Schedule(*args))))
        # At equality in the strict probe condition the test is inconclusive.
        upper,plan=bounds(722,137,4,45)
        self.assertEqual((plan.count,upper),(548,549))

    def test_drop_order(self):
        for args,order,count,length in (
                ((74848,2475,28,95),1,69640,80),
                ((88482,2853,29,98),-1,88822,89)):
            _,plan=bounds(*args)
            self.assertEqual((plan.order,plan.count),(order,count))
            self.assertEqual(_missing(plan.board,order),2)
            self.assertEqual(_missing(plan.board,-order),3)
            grids=list(boxes(Schedule(*args,plan=plan)))
            self.assertEqual(len(grids),length)
            check(*args,count,grids)

    def test_families(self):
        for many in (False,True):
            for r in range(4 if many else 2,14):
                for wide in (False,True):
                    args,n=family(r,wide,many=many,padding=r%2,periods=r%3)
                    u,p=bounds(*args)
                    self.assertEqual((u,p.count),(n,n),args)
                    s=Schedule(*args,plan=p)
                    check(*args,n,list(boxes(s)))
                    self.assertEqual(s.count,n)
                    for i in range(s.T if p.order else 0):
                        self.assertEqual(s._focus(s._rank(i)),i)

    def test_rescaling(self):
        for args in ((391,193,31,9),(193,391,31,9),(193*17+4,391*17+16,9*17,31*17)):
            s=Schedule(*args)
            self.assertEqual(s.count,270)
            check(*args,s.count,list(boxes(s)))

    def test_giant(self):
        r=2**300
        for many in (False,True):
            for wide in (False,True):
                args,n=family(r,wide,many=many)
                u,p=bounds(*args)
                self.assertEqual(u,n)
                self.assertTrue(verify(*args,n,p))
                self.assertFalse(verify(*args,n+1,p))
                s=Schedule(*args)
                for i in {0,s.frames//2,s.frames-1}:
                    j=s.parts(i)//2
                    g=s.grid_at(i,j,s.runs(i,j)//2)
                    if g:
                        self.assertTrue(verify_grids(*args,1,[g]))
                if wide:
                    self.assertGreater(s.frames,r)

    def test_damaged(self):
        args=391,193,9,31
        _,p=bounds(*args)
        for w in (None,replace(p,count=p.count+1),replace(p,order=bool(p.order)),
                  replace(p,board=replace(p.board,flip=0)),replace(p,method="grids"),
                  replace(p,board=replace(p.board,m=6)),replace(p,order=-p.order)):
            self.assertFalse(verify(*args,270,w))
            if w is not None:
                with self.assertRaises(ValueError):
                    Schedule(*args,plan=w)
        s=Schedule(*args)
        for i,j,r in ((-1,0,0),(s.frames,0,0),(0,-1,0),(0,0,-1),(1,0,1),(1,1,0),(True,0,0)):
            with self.assertRaises(IndexError):
                s.grid_at(i,j,r)
        with self.assertRaises(ValueError):
            verify(*args,False,p)
        self.assertFalse(verify(382,193,9,31,263,p))
        self.assertEqual(bounds(20,20,2,2),(None,None))

    def test_minimum(self):
        for a in range(2,18):
            for b in range(a+1,2*a):
                if gcd(a,b)>1:
                    continue
                for n in range(1,a):
                    self.assertEqual(_minimum(n,a,-b,-b),min(-j*b%a for j in range(1,n+1)))
                    self.assertEqual(_minimum(n,a,b,b),min(j*b%a for j in range(1,n+1)))

    def test_deficits(self):
        for many in (False,True):
            for r in range(4,18):
                for wide in (False,True):
                    args,_=family(r,wide,many=many)
                    _,p=bounds(*args)
                    for order in (1,-1):
                        t=p.board
                        rest=t.n
                        miss=0
                        for length,step in _groups(t,order):
                            for _ in range(length):
                                pos=(rest*t.tau+t.L-1)//t.L
                                rest-=step
                                miss+=max(0,(pos*t.L-rest*t.tau-t.F+t.b-1)//t.b)
                        self.assertEqual(rest,0)
                        self.assertEqual(_missing(t,order),miss)

    def test_correction(self):
        args=314375011,3021,5,503
        # The optional return uses an existing primitive in arc_schedule.
        s=Schedule(*args)
        self.assertEqual(s.plan.method,"correction")
        check(*args,s.count,list(boxes(s)))


if __name__=="__main__":
    unittest.main()
