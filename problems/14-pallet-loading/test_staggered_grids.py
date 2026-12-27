"""Five-input regressions for staggered grids, returns and changes of lengths."""
from dataclasses import replace
from unittest import TestCase
from unittest.mock import patch

from audit_turns import check
import capacity_lift as lift
from classify import classify
from cyclic import verify_grids
from effective import decide
from multiples import bounds, verify, Plan
from paired_crossings import Pair
from staggered_grids import Staggered, Enlarged


def family(q, M, J, K, d):
    a = 4*q*M+2*q+2
    s, t = q*(2*M+1), 2*q*M+1
    b = d*a+1
    return (J*a+s)*b, (K*a+t)*b, a, b


def odd(q, U, g, K):
    A = (g+1)*U-1
    s, t = A-g-1, q*(A-U)
    a = q*A
    b = 2*U*a+1
    return (a+s)*b, (K*a+t)*b, a, b


class StaggeredTests(TestCase):
    def checked(self, dims, n, mode=None):
        upper, p = bounds(*dims)
        self.assertEqual((upper, p.count), (n,n))
        if mode:
            self.assertEqual(p.mode, mode)
        self.assertTrue(verify(*dims, n, p))
        self.assertFalse(verify(*dims, n+1, p))
        self.assertTrue(verify(*dims, 1, p))
        for i in (0, n//3, n//2, n-1):
            self.assertTrue(verify_grids(*dims, 1, [p.tile_at(i)]))
        with self.assertRaises(IndexError):
            p.tile_at(n)
        return p

    def test_table(self):
        for W,H,a,b,n in (
                (336,567,10,21,907), (368,667,11,23,970),
                (682,1209,15,31,1773), (1147,1702,18,37,2931),
                (1598,2773,23,47,4099), (1548,1591,14,43,4091)):
            for args in ((W,H,a,b), (7*H+5,7*W+4,7*b,7*a)):
                p = self.checked(args,n,"staggered")
                for k, fits in ((n,True),(n+1,False)):
                    self.assertEqual(classify(*args,k).result, "YES" if fits else "NO")
                    self.assertEqual(decide(*args,k),fits)
            if n in (970,4091):
                check(*args,n,(p.tile_at(i) for i in range(n)))

    def test_height(self):
        for q, M in ((2,3), (3,6), (41,21), (2**77+1,2**114+15)):
            for d in (M-1,M,M+5):
                for K in (M-1,M,M+1):
                    dims = family(q,M,1,K,d)
                    W,H,a,b = dims
                    n = W*H//(a*b)-int(min(d,K)<M)
                    self.checked(dims,n)
        for dims,n in (((4004,6643,30,91),9742),((4004,9373,30,91),13747)):
            self.assertEqual(classify(*dims,n).result,"YES")
            self.assertEqual(classify(*dims,n+1).result,"NO")

    def test_returns(self):
        q = 2**117+9
        M = (q-1)*q+1
        args = family(q,M,q,q,M)
        W,H,a,b = args
        n = W*H//(a*b)
        with patch.object(Staggered, "layer", side_effect=AssertionError), \
                patch.object(Plan, "tile_at", side_effect=AssertionError):
            high,p = bounds(*args)
            self.assertEqual((high,p.count,p.mode),(n,n,"staggered"))
            self.assertTrue(verify(*args,n,p))
            for bad in (replace(p,a=a+1),replace(p,d=2),replace(p,periods=0),
                        replace(p,mode="enlarged"),replace(p,transpose=1)):
                self.assertFalse(verify(*args,n,bad))
        w = Staggered(p.a,p.d,p.t,p.s,p.k)
        self.assertEqual(w.returns,q-1)
        for z in (1,q//2,q-1):
            i = q*((z*(q-1))*a//w.t+1)
            start, end = w.layer(i).total(True), w.layer(i+1).total(False)
            self.assertLess(start, end)
            for index in (start-1,start,(2*start+end)//3,end-1,end):
                with patch.object(Staggered, "_return", autospec=True,
                                  side_effect=Staggered._return) as turn:
                    self.assertTrue(verify_grids(*args,1,[p.tile_at(index)]))
                if start <= index < end:
                    turn.assert_called_once()
                    _, offset, old, new = turn.call_args.args
                    self.assertEqual((offset,old.i,new.i),(index-start,i,i+1))
                else:
                    turn.assert_not_called()
        self.checked(family(q,M,q,q,M-1),
                     W*H//(b*b)*(b-a)//a-1)

    def test_enlarged(self):
        for U,g in ((5,8),(7,13),(11,20),(2**141+1,2**160+9)):
            for K in (U-1,U,U+1):
                W,H,a,b = dims = odd(2,U,g,K)
                n = W*H//(a*b)-int(K<U)
                with patch.object(Pair, "word", side_effect=AssertionError), \
                        patch.object(Enlarged, "read", side_effect=AssertionError):
                    high,p = bounds(*dims)
                    self.assertEqual((high,p.count),(n,n))
                    self.assertTrue(verify(*dims,n,p))
                p = self.checked(dims,n,"enlarged" if K>=U else None)
                if K>U:
                    first = (a+p.s)*(H-a*b)//a
                    for j in (first-1,first):
                        self.assertTrue(verify_grids(*dims,1,[p.tile_at(j)]))
        with self.assertRaises(ValueError):
            Enlarged(93,10,37,83)

    def test_lengths(self):
        self.assertTrue(lift.matches(1,0,3,2,3))
        self.assertFalse(lift.matches(2,0,3,2,3))
        self.assertEqual(3279*1811//(54*113),973)
        for args in ((3279,1811,54,113),(3395,1873,56,117),(1873,3395,117,56),
                     (11*3395+9,11*1873+2,11*56,11*117)):
            upper,p = lift.bounds(*args)
            self.assertEqual((upper,p.count),(970,970))
            self.assertTrue(lift.verify(*args,970,p))
            self.assertFalse(lift.verify(*args,971,p))
            self.assertFalse(lift.verify(*args,970,replace(p,p=True)))
            self.assertFalse(lift.verify(*args,970,replace(p,R=1)))
            self.assertFalse(lift.verify(*args,970,replace(p,a=p.a+1)))
            self.assertFalse(lift.verify(*args,970,object()))
            check(*args,970,(p.tile_at(i) for i in range(970)))
            for n in (970,971):
                self.assertEqual(classify(*args,n).result,"YES" if n==970 else "NO")
                self.assertEqual(decide(*args,n),n==970)
        self.assertEqual(lift.bounds(3394,1873,56,117),(None,None))

    def test_uneven(self):
        for w in (Staggered(14,3,8,9,2), Staggered(30,10,22,26,5)):
            for i in range(1,w.s+1):
                row = w.layer(i)
                for left in (False,True):
                    x = 0
                    for j in range(w.q):
                        x += row.edge(j,left)
                        self.assertEqual(x,row.sums(j+1,left))
        for args in ((14,2,8,9,2), (14,3,8,9,1), (15,2,5,9,2)):
            with self.assertRaises(ValueError):
                Staggered(*args)
