"""Regression tests and the family in signed-blocks.tex."""
from dataclasses import replace
from itertools import product
import unittest

import signed_blocks as sb


def family(k,T,q,gamma,p,j,h=0,ell=None):
    """ell >= T >= 4*k*gamma+5, q >= 2, p >= gamma, h,j >= 0. Use p >= 1 if k > 1."""
    if ell is None:
        ell = T
    tau=1+k*h
    z = k*((T-1)*q+1)-1
    L = k*ell*tau+1
    a = z*L+k*tau
    b = p*a + (a+L)//k
    w = k*T+z
    Q = (q+1)*w + (z*z+a)//k + j*a
    D, F, E = gamma*a+T*L-tau, q*L-tau, k*T*tau
    W, H = Q*b-D, (z+q*k+k)*b-F
    n,rem = divmod(W*H,a*b)
    assert rem == D*F+b*E
    return W,H,a,b,n-1


def interval(q,d,h,j):
    """The interval family. Use q>=3, d>=1, 0<=h<=q and j>=0."""
    y=8*(q+5)*q+1
    L=2*y+1
    z=4*q+1
    a=z*L+1
    b=d*a+L
    D,F=5*L-y,q*L-1
    m=5*q+2
    H=m*b-F
    w=5+y*z
    first=m*w-5*z
    Q=first+((5+h+m*D)*pow(b,-1,a)-first)%a+j*a
    W=Q*b-D
    n,r=divmod(W*H,a*b)
    assert r==D*F+b*(5+h)
    return W,H,a,b,n-1


class BlockTests(unittest.TestCase):
    def test_interval(self):
        for q in (3,4,7,19,129,2**81):
            for h in (0,1,q//2,q):
                *board,n=interval(q,1,h,0)
                p=sb.bounds(*board)
                self.assertGreaterEqual(p.extra,q)
                self.assertEqual((p.lower,p.upper,p.slots),(n,n,3*q+3))
                self.assertTrue(sb.verify(*board,n,p))
                self.assertIs(sb.decide(*board,n+1),False)
                self.assertTrue(sb.verify_bits(*board,n,sb.encode(*board)))
                self.assertFalse(sb.verify_bits(*board,n+1,sb.encode(*board)))

    def test_opening(self):
        case = (7474,721,55,61)
        p = sb.bounds(*case)
        self.assertEqual((p.k,p.z,p.q,p.T,p.L,p.y,p.tau), (1,9,2,5,6,1,1))
        self.assertEqual((p.lower,p.upper,p.w,p.slots), (1605,1605,14,9))
        self.assertTrue(sb.verify(*case,1605,p))
        self.assertFalse(sb.verify(*case,1606,p))
        self.assertIs(sb.decide(*case,1606),False)

    def test_orders(self):
        for params in ((1,5,2,0,0,0),(1,9,2,1,1,5),(2,5,2,0,1,0),
                       (3,17,4,1,2,0),(7,91,8,3,3,7,12,351)):
            W,H,a,b,n = family(*params)
            for g,turn,swap in product((1,7),(0,1),(0,1)):
                A,B=(H,W) if turn else (W,H)
                x,y=(b,a) if swap else (a,b)
                four=A*g+g//2,B*g+g-1,x*g,y*g
                p=sb.bounds(*four)
                self.assertIsNotNone(p)
                self.assertEqual(p.flip,bool(turn))
                self.assertEqual(p.scale,g)
                self.assertEqual((p.k,p.T,p.q,p.gamma),params[:4])
                self.assertEqual((p.lower,p.upper,p.slots),(n,n,3*params[2]+3))
                for t in (1,n-1,n):
                    self.assertTrue(sb.verify(*four,t,p))
                    self.assertIs(sb.decide(*four,t),True)
                self.assertIs(sb.decide(*four,n+1),False)

    def test_large(self):
        for m in (3,19,72,181):
            x=2**m
            k,q,gamma=x+1,x+3,x+7
            T=4*k*gamma+x+5
            *data,n=family(k,T,q,gamma,x+9,x)
            p=sb.bounds(*data)
            self.assertEqual((p.upper,p.lower,p.slots),(n,n,3*q+3))
            self.assertTrue(sb.verify(*data,n,p))
            self.assertIs(sb.decide(*data,n+1),False)
            bits=sb.encode(*data)
            self.assertEqual(len(bits),14*max(data).bit_length()+1)
            self.assertTrue(sb.verify_bits(*data,n,bits))
            self.assertFalse(sb.verify_bits(*data,n+1,bits))
            self.assertTrue(p.grid_at(0))
            self.assertTrue(p.grid_at(3*q+2))

    def test_bits(self):
        board=(7474,721,55,61)
        bits=sb.encode(*board)
        self.assertEqual(len(bits),183)
        self.assertTrue(sb.verify_bits(*board,1605,bits))
        self.assertFalse(sb.verify_bits(*board,1606,bits))
        for bad in (None,1,bits.encode(),bits[:85],bits+'0',bits[:-1]+'x'):
            self.assertFalse(sb.verify_bits(*board,1605,bad))
        for i,c in enumerate(bits):
            wrong=bits[:i]+('1' if c=='0' else '0')+bits[i+1:]
            self.assertFalse(sb.verify_bits(*board,1605,wrong))
        self.assertIsNone(sb.encode(28*61-29,721,55,61))

    def test_limits(self):
        data=(7474,721,55,61)
        p=sb.bounds(*data)
        for bad in (None,object.__new__(sb.Plan),replace(p,flip=0),replace(p,k=True),
                    replace(p,q=p.q+1),replace(p,scale=5)):
            self.assertFalse(sb.verify(*data,p.upper,bad))
        for i in (-1,True,p.slots):
            with self.assertRaises(IndexError):
                p.grid_at(i)
        with self.assertRaises(ValueError):
            sb.decide(*data,0)
        with self.assertRaises(ValueError):
            sb.bounds(10,11,3,False)
        self.assertIsNone(sb.decide(80,82,11,13,9))
        # The upper comparison also applies one step before the ladder fits.
        data=(28*61-29,721,55,61)
        p=sb.bounds(*data)
        self.assertGreater(p.upper,0)
        self.assertEqual((p.lower,p.slots),(0,0))
        self.assertIs(sb.decide(*data,p.upper),None)
        self.assertIs(sb.decide(*data,p.upper+1),False)


if __name__=='__main__':
    unittest.main()

