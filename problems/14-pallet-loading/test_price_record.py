"""Bit-level tests for shifted row prices. All inputs are binary integers."""

import unittest
from fractions import Fraction

from marked_prices import Price, box
from price_record import encode, read, certify, _field


class PriceRecordTests(unittest.TestCase):
    def test_examples(self):
        for q,cost,length in (
            ((137,30,7,9,65),Fraction(1819,28),29),
            ((56,21,5,6,39),Fraction(389,10),27),
        ):
            for A,B,a,b,n in (q,(q[1],q[0],q[3],q[2],q[4])):
                args=A,B,a,b,n
                bits=certify(*args)
                self.assertEqual(len(bits),length)
                p=read(*args,bits)
                self.assertEqual(box(A,B,a,b,p,0,0,A,B),cost)
                self.assertIsNone(read(A,B,a,b,n-1,bits))
                self.assertIsNone(certify(A,B,a,b,n-1))
                self.assertEqual(bits, encode(*args,p))
                for f in (bits[:j] for j in range(1,len(bits))):
                    self.assertIsNone(read(*args,f))
                for j in range(len(bits)):
                    s=bits[:j]+str(1-int(bits[j]))+bits[j+1:]
                    proof=read(*args,s)
                    if proof is not None:
                        self.assertLess(box(A,B,a,b,proof,0,0,A,B),n)
                        self.assertEqual(encode(*args,proof),s)

    def test_wrong_fields(self):
        args=(137,30,7,9,65)
        p=Price(False,8,6,18,14)
        code=encode(*args,p)
        self.assertEqual(read(*args,code),Price(False,4,3,9,7))
        def literal(*nums):
            return "0"+''.join(_field(v) for v in nums)
        for s in ("",None,False,code.encode(),code[:-1],code+"1",code+"Z",
                  literal(4,0,9,7),literal(4,3,0,0),literal(8,6,9,7),
                  literal(4,3,18,14),literal(4,3,9),literal(4,3,9,7,0),
                  "0111100100"+code[8:],"01","00","011"):
            self.assertIsNone(read(*args,s))
        with self.assertRaises(ValueError):
            encode(*args,p._replace(z_den=0))

    def test_exponential(self):
        for j in (2,2**127+3,2**768+7):
            s,c=2*j+3,j+1
            q=(c-1)*(s+1)+1
            u=(c*(s+1)+1)*j
            a,b=q*u+1,(q+1)*u+1
            H=q*a+s*b
            t=c*u
            W=t*q*b+u-j
            n=t*(q*q+s*(q+1))
            args=W,H,a,b,n
            code=certify(*args)
            z=read(*args,code)
            self.assertEqual(encode(*args,z),code)
            self.assertLess(box(W,H,a,b,z,0,0,W,H),n)
            self.assertGreaterEqual(box(W,H,a,b,z,W-b,H-a,W,H),1)


if __name__=="__main__":
    unittest.main()
