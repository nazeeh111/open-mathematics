"""Arithmetic checks and direct replays for residue_windows."""

from dataclasses import replace
from itertools import product
import unittest

import residue_windows as rw


def board(h, d, j):
    a = 186*h + 35
    b = d*a + 101*h + 19
    W, H = (17+j*a)*b - 239*h - 45, 15*b - 11*h - 2
    return W, H, a, b, 255*d + 117 + j*H


def growing(k,w,q,h,d,j,ell=1):
    """Free parameters of the extended family under Corollary 8.2."""
    t = k*(w-1) + 1
    tau = q*t*h + 1
    L = (k+1)*tau + h
    z = q*(t*(k+1)-2*k)
    K = k*d + (-pow(q,-1,k)) % k
    a = z*L + k*tau
    b = (K*a+L)//k
    D,F,E = ell*a+w*L+tau, q*L-tau, (k*w+1)*tau-1
    W,H = (2*k*w+t+j*a)*b-D, (z+2*q*k)*b-F
    n, rem = divmod(W*H,a*b)
    assert rem == D*F+b*E
    return W,H,a,b,n-1


def long_case(k):
    """An extra long-board family with growing k."""
    z, L, E = k**3-k*k+1, k+1, k*k
    a = z*L+k
    b = 4*a**3+((k-1)*a+L)//k
    D = a+k*L+1
    H = (z+2*k)*b-k
    Q = 800*a**4+1
    Q += ((E+D*(z+2*k))*pow(H,-1,a)-Q) % a
    W = Q*b-D
    return W,H,a,b,W*H//(a*b)-1


class WindowTests(unittest.TestCase):
    def test_opening(self):
        self.assertEqual(board(1,1,1),(80874,5102,221,341,5474))
        A,B,a,b,n = board(1,1,1)
        self.assertEqual(A*B,(n+1)*a*b+17673)
        self.assertEqual(rw.grids(A,B,a,b),(
            (0,0,341,221,9,3), (3082,0,221,341,352,2),
            (2444,682,341,221,230,20), (0,669,221,341,11,13)))
        self.assertEqual(board(0,1,0),(873,808,35,54,372))
        self.assertEqual(len(rw.grids(873,808,35,54)),4)

    def test_scaled_and_transposed(self):
        cases = ((0,1,0),(1,1,1),(2,3,2),(100,387,200),(0,1,10000),
                 (2**1024,2**1032,2**522+1))
        for (h,d,j),g,flip,swap in product(cases,(1,17,2**131+1),(0,1),(0,1)):
            W,H,a,b,n = board(h,d,j)
            A,B = (H,W) if flip else (W,H)
            u,v = (b,a) if swap else (a,b)
            data = (A*g+g-1,B*g+g//2,u*g,v*g)
            p = rw.bounds(*data)
            self.assertIsNotNone(p)
            self.assertEqual(p.flip,bool(flip))
            self.assertEqual(p.corner,(5,2*d+1,j))
            self.assertEqual(p.upper,n)
            self.assertIs(rw.decide(*data,n+1),False)
            grids = rw.grids(*data)
            for target in (1,n-1,n):
                self.assertIs(rw.decide(*data,target),True)
                self.assertTrue(rw.verify(*data,target,p))
                self.assertTrue(rw.verify_grids(*data,target,grids))
            self.assertFalse(rw.verify_grids(*data,n+1,grids))

    def test_growing(self):
        for power in (1,2,3,8,32,161,512):
            x=2**power
            data=growing(x,x+1,x+1,x,x,x,ell=x//2)
            *four,n=data
            p=rw.bounds(*four)
            self.assertEqual(p.upper,n)
            self.assertTrue(p.exact)
            self.assertEqual(p.k,x)
            self.assertEqual(p.ell,x//2)
            self.assertEqual(p.corner,(x*x+1,x*x+x-1,x))
            self.assertIs(rw.decide(*data),True)
            self.assertIs(rw.decide(*four,n+1),False)
            self.assertTrue(rw.verify_grids(*data,rw.grids(*four)))

    def test_width_quotients(self):
        for ell in (0,1,2,3,4,8,11):
            k,w,q,h,d,j = 3,23,5,2,11,7
            *data,n = growing(k,w,q,h,d,j,ell)
            plan = rw.bounds(*data)
            self.assertEqual(plan.ell,ell)
            self.assertTrue(rw.verify(*data,n,plan))
            self.assertIs(rw.decide(*data,n+1),False)
            self.assertTrue(rw.verify_grids(*data,n,rw.grids(*data)))
            self.assertFalse(rw.verify(*data,n,replace(plan,ell=ell+1)))

    def test_long(self):
        for k in (4,5,6,19,2**127+1):
            *data,n = long_case(k)
            p = rw.bounds(*data)
            self.assertIsNotNone(p)
            self.assertTrue(p.long)
            self.assertEqual(p.upper,n)
            self.assertTrue(rw.verify(*data,n,p))
            self.assertIs(rw.decide(*data,n),True)
            self.assertIs(rw.decide(*data,n+1),False)
            self.assertIsNone(rw.grids(*data))

    def test_unknown(self):
        self.assertIsNone(rw.bounds(10,13,3,5))
        self.assertIsNone(rw.decide(10,13,3,5,2))
        # The upper test also applies to the earlier 19 by 59 example.
        # The witness there belongs to a different construction.
        data = (7522,878,19,59)
        self.assertEqual(rw.bounds(*data).upper,5890)
        self.assertIsNone(rw.decide(*data,5890))
        self.assertIs(rw.decide(*data,5891),False)

    def test_malformed(self):
        *data,n = board(1,1,1)
        p = rw.bounds(*data)
        for q in (None,object.__new__(rw.Plan),replace(p,W=p.W+1),
                  replace(p,flip=0),replace(p,q=True),1):
            self.assertFalse(rw.verify(*data,n,q))
        g = rw.grids(*data)
        class Tricky(tuple):
            pass
        for bad in (None,(),g+g,g[:-1],(g[0],g[0])+g[2:],(g[0][:-1],)+g[1:],
                    ((True,)+g[0][1:],)+g[1:],(Tricky(g[0]),)+g[1:],Tricky(g)):
            self.assertFalse(rw.verify_grids(*data,n,bad))
        with self.assertRaises(ValueError):
            rw.decide(0,10,2,3,1)
        with self.assertRaises(ValueError):
            rw.decide(*data,True)


if __name__ == "__main__":
    unittest.main()
