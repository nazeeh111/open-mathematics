"""Cross-check modular rejection codes and exact thresholds."""
from itertools import product
from unittest import TestCase

from scale_bounds import Scale, upper
from scale_code import certificate, check, decode, encode


class PackedTests(TestCase):
    def test_exhibited(self):
        pair = Scale(True, 4, 13, 3, 10), Scale(False, 7, 2, 10, 3)
        dims = 164, 135, 7, 23
        code = 202158649349319745072389
        self.assertEqual(encode(*dims,pair), code)
        self.assertTrue(check(*dims,137,code))
        self.assertFalse(check(*dims,136,code))
        self.assertEqual(encode(*dims,decode(*dims,code)),code)
        self.assertIsNone(certificate(24,22,3,5,35))
        self.assertTrue(check(1,1,1,2,1,66))

    def test_all_input_orders(self):
        for dims in product(range(1,6), range(1,6), range(1,5), range(1,5)):
            A,B,a,b = dims
            N = A*B + int(min(A,B) < max(a,b))
            n = upper(*dims)
            if n:
                self.assertIsNone(certificate(*dims,n))
            c = certificate(*dims,n+1)
            self.assertTrue(0 <= c < 4*N**6)
            self.assertTrue(check(*dims,n+1,c))
            self.assertEqual(encode(*dims,decode(*dims,c)),c)
            if n:
                self.assertFalse(check(*dims,n,c))

    def test_field_limits(self):
        args = 2477,756,2,41
        s = Scale(True,2483,49938,2,41)
        self.assertGreater(s.dx*s.dy,args[0]*args[1])
        self.assertEqual(decode(*args,encode(*args,(s,)))[0].ratios(),s.ratios())
        for g in (1,1<<600):
            for a,b in ((7,23),(23,7)):
                d = 164*g+g-1,135*g,a*g,b*g
                self.assertTrue(check(*d,137,certificate(*d,137)))
                self.assertIsNone(certificate(*d,136))

    def test_malformed(self):
        for c in (False,-1,4*15**6,None,"34",(1,2),1.5):
            self.assertFalse(check(3,5,1,2,9,c))
        for bad in ((),(False,),[Scale(False,1,1,1,1)],
                    (Scale(False,2,1,1,1),), (Scale(True,1,1,0,1),)):
            self.assertRaises(ValueError,encode,1,1,1,1,bad)
