import unittest
from dataclasses import replace
from math import gcd
from bands import Bands
from classify import classify
from cyclic import Grid, bar_bound, representations, verify_grids
from crossing import (Crossings, _ceiling, crossing_limit, interlace,
                      _two_layer_exclusion, verify_crossing)
from test_cyclic import can_place, replay


def small_table(z, W):
    if z.R*z.T>1000:
        raise ValueError("only for diagnostic expansion on small tables")
    table=Crossings(z,W)
    return [grid for i in range(z.R+1) for j in range(z.T+1)
            for kind in ("A","B") if (i if kind=="A" else j)
            and (grid:=table.segment(kind,i,j)) is not None]


def replay_by_row(test,W,H,a,b,n,gs):
    """Independent unit-cell replay of each tile, using a bit per cell."""
    rows=[0]*H
    count=0
    for g in gs:
        test.assertIn((g.w,g.h),[(a,b),(b,a)])
        for j in range(g.rows):
            y=g.y+j*g.h
            test.assertTrue(0<=y<=H-g.h)
            for i in range(g.columns):
                x=g.x+i*g.w
                test.assertTrue(0<=x<=W-g.w)
                mask=((1<<g.w)-1)<<x
                for row in range(y,y+g.h):
                    test.assertFalse(rows[row]&mask)
                    rows[row]|=mask
                count+=1
    test.assertEqual(count,n)
    return W*H-sum(row.bit_count() for row in rows)


def negative(R,T):
    a,b=T*(T+1)+1,T*T
    p=a*b
    Z=a*(T-1)
    W=3*p-R-(R+T)*Z
    H=R*T*a + T*(T+1)*b
    K=R*T*T
    return W,H,a,b,(W*H-K)//p


class CrossingTests(unittest.TestCase):
    def test_pair_of_floors(self):
        for p in range(2,23):
            for U in range(1,p):
                for S in range(2,19):
                    for L in range(1,S):
                        cost = lambda i: U*i//p
                        expected = min(cost(s)+((S-s)//L)*cost(L)+cost((S-s)%L)
                                       for s in range(L))
                        self.assertEqual(_ceiling(L,U,p,S),expected)

    def test_table(self):
        branch=set()
        for a in range(2,12):
            for b in range(2,12):
                if gcd(a,b)!=1:
                    continue
                for R in range(1,a):
                    for T in range(1,b):
                        if gcd(R,T)!=1:
                            continue
                        for d in {1,min((a-1)//R,(b-1)//T)}:
                            z=Bands(a,b,R,T,d,2*a*b,b)
                            j=crossing_limit(z)
                            branch.add(z.ceiling-j)
                            self.assertLessEqual(z.ceiling-1,j)
                            self.assertLessEqual(j,z.ceiling)
                            for extra in (0,1):
                                W=z.base+(extra-j)*a*b
                                n=(W*z.height-z.waste)//(a*b)
                                args=W,z.height,a,b,n
                                self.assertTrue(verify_crossing(*args,z))
                                out=small_table(z,W)
                                self.assertTrue(verify_grids(*args,out))
                                self.assertEqual(n,sum(g.columns*g.rows for g in out))
        self.assertEqual(branch,{0,1})

    def test_404(self):
        args=404,146,11,20,268
        z=interlace(*args)
        self.assertEqual((z.savings,crossing_limit(z),z.ceiling),(1,2,2))
        t=Crossings(z,404)
        diff=lambda i,j: t.meet(i,j)[1]-t.meet(i,j)[0]
        self.assertEqual([[diff(i,j) for j in range(1,5)] for i in range(1,4)],
                         [[0,0,1,3],[0,2,2,0],[3,1,0,0]])
        gs=small_table(z,404)
        self.assertEqual(len(gs),19)
        self.assertEqual(len(replay(self,*args,gs)),24)
        with self.assertRaises(IndexError):
            t.meet(0,1)
        with self.assertRaises(ValueError):
            Crossings(z,184)
        self.assertFalse(verify_crossing(*args,replace(z,transpose=True)))
        self.assertFalse(verify_crossing(404,146,11,20,269,z))
        self.assertTrue(verify_crossing(404*9+1,146*9+4,180,99,268,z))
        self.assertTrue(verify_crossing(146,404,11,20,268,replace(z,transpose=True)))

    def test_last_width(self):
        self.assertEqual(negative(3,5),(1330,1215,31,25,2085))
        for R in (3,4,5,8,21,2**520):
            T=2*R-1
            args=negative(R,T)
            W,H,a,b,n=args
            k=R*T*T
            self.assertEqual(W*H-n*a*b,k)
            self.assertEqual((bar_bound(W,H,a),bar_bound(W,H,b)),(k,k))
            self.assertEqual(representations(H,a,b),1)
            self.assertEqual(representations(W,a,b),2)
            self.assertIs(interlace(*args),False)
            self.assertIs(interlace(5*H+1,5*W+2,5*b,5*a,n),False)
            bigger=W+a*b,H,a,b,n+H
            z=interlace(*bigger)
            self.assertTrue(verify_crossing(*bigger,z))
            self.assertEqual(crossing_limit(z),z.ceiling-1)
            self.assertTrue(_two_layer_exclusion(W,z))
            self.assertFalse(_two_layer_exclusion(bigger[0],z))
            table=Crossings(z,bigger[0])
            for i,j in [(1,T-1),(R,1),((R+1)//2,(T+1)//2)]:
                x,y=table.meet(i,j)
                self.assertTrue(0<=x<=y<=bigger[0])
                for kind in "AB":
                    g=table.segment(kind,i,j)
                    if g:
                        self.assertTrue(verify_grids(*bigger[:4],1,[g]))
        for R in (2,3,9,2**640):
            args=negative(R,R+1)
            z=interlace(*args)
            self.assertEqual(crossing_limit(z),z.ceiling)
            self.assertTrue(verify_crossing(*args,z))

    def test_promises_and_dispatch(self):
        # The diagonal obstruction would be false without the waste promise.
        args = 651,241,16,27,363
        with self.assertRaises(ValueError):
            interlace(*args)
        gs = [Grid(x,y,16,27,12,3) for x,y in ((0,0),(216,80),(459,160))]
        gs.extend(Grid(x,y,27,16,c,5) for x,y,c in
                  ((0,81,8),(192,0,17),(0,161,17),(408,80,9)))
        self.assertTrue(verify_grids(*args,gs))
        self.assertEqual(replay_by_row(self,*args,gs),75)
        self.assertNotEqual(classify(*args).result,"NO")
        for W,H,a,b,n,answer in ((404,146,11,20,268,"YES"),
                                  (1330,1215,31,25,2085,"NO"),
                                  (2105,1215,31,25,3300,"YES")):
            for p in [(W,H,a,b,n),(3*H+1,3*W+2,3*b,3*a,n)]:
                result = classify(*p)
                self.assertEqual(result.result,answer)
                if answer=="YES":
                    self.assertTrue(verify_crossing(*p,result.witness,result.board))
                    if W==2105 and p[0]==W:
                        self.assertEqual(replay_by_row(self,*p,small_table(result.witness,W)),75)

    def test_against_cells(self):
        for H in range(1,11):
            for W in range(H,15):
                for a in range(2,6):
                    for b in range(a+1,8):
                        if gcd(a,b)!=1:
                            continue
                        n=W*H//(a*b)
                        if not n:
                            continue
                        args=W,H,a,b,n
                        try:
                            outcome=interlace(*args)
                        except ValueError:
                            continue
                        if outcome is None:
                            continue
                        self.assertEqual(bool(outcome),can_place(*args))
                        if outcome:
                            self.assertTrue(verify_crossing(*args,outcome))


if __name__=="__main__":
    unittest.main()
