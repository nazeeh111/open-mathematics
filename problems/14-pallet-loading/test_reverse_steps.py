"""Decision and indexing checks for backward steps."""
from dataclasses import replace
from unittest import TestCase
from unittest.mock import patch

from audit_reverse_steps import compare
from classify import classify
from cyclic import verify_grids
from effective import decide
from inverse_stacks import bounds
from reverse_steps import Backward, find, verify


class BackwardTests(TestCase):
    def test_last_tile(self):
        self.assertEqual(bounds(992,1760,21,32)[1].count,2597)
        for args in ((992,1760,21,32),(17601,9929,320,210)):
            p = find(*args)
            self.assertEqual(p.count,2598)
            self.assertEqual(p.parameters(),(1,2,2,4))
            compare(args,p)
            for n,ok in ((2598,True),(2599,False)):
                self.assertEqual(verify(*args,n,p),ok)
                self.assertEqual(classify(*args,n).result,"YES" if ok else "NO")
                self.assertEqual(decide(*args,n),ok)

    def test_fields(self):
        args = 720,432,13,24
        p = find(*args)
        self.assertEqual((p.parameters(),p.count),((2,5,2,12),996))
        for i in (True,0.5,-1,p.count):
            with self.assertRaises(IndexError):
                p.tile_at(i)
        for bad in (object(),replace(p,t=p.t+1),replace(p,J=p.J+1),
                    replace(p,offset=-1),replace(p,offset=False),
                    replace(p,transpose=int(p.transpose)),replace(p,offset=2**90)):
            self.assertFalse(verify(*args,1,bad))
        self.assertIsNone(find(721,432,13,24))
        self.assertIsNone(find(16,8,2,3))
        with self.assertRaises(ValueError):
            find(*args,True)
        with self.assertRaises(ValueError):
            verify(*args,0,p)

    def test_offset(self):
        args = 42,42,5,6
        self.assertIsNone(find(*args))
        p = find(*args,1)
        self.assertEqual(p.count,58)
        self.assertTrue(verify(*args,58,p))
        self.assertFalse(p.transpose)
        self.assertFalse(verify(*args,58,replace(p,transpose=True)))
        compare(args,p)

    def test_threshold(self):
        for h,l,e,x in ((1,4,2,11),(2,2,2,5),(2,4,3,13),(3,5,2,11),(4,6,5,33)):
            a = h*l*x+1
            for extra in (-1,0,2):
                b = (a-x)*l+extra*a
                if b<=a:
                    continue
                for K in (l-1,l,l+2):
                    W,H = (a+h*x)*b,((K+1)*a-h*l*e)*b
                    n = W*H//(a*b)
                    ok = extra>=0 and K>=l
                    args = W,H,a,b
                    self.assertEqual(find(*args) is not None,ok)
                    self.assertEqual(classify(*args,n).result,"YES" if ok else "NO")
                    self.assertEqual(decide(*args,n),ok)
                    self.assertEqual(classify(*args,n-1).result,"YES")
                    self.assertTrue(decide(*args,n-1))

    def test_large(self):
        h,l,e = 2**77+1,2**85+5,2**101-1
        x = l*e+1
        a = h*l*x+1
        b = l*(a-x)
        W,H = (a+h*x)*b,((l+1)*a-h*l*e)*b
        with patch.object(Backward,"_read",side_effect=AssertionError):
            p = find(W,H,a,b)
            self.assertEqual(p.parameters(),(1,l,e,h*e))
            self.assertTrue(verify(W,H,a,b,W*H//(a*b),p))
        for i in (0,1,p.count//2,p.count-1):
            self.assertTrue(verify_grids(W,H,a,b,1,[p.tile_at(i)]))
