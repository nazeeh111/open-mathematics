"""Original-wall and raw binary tests for the four-grid capacity algorithm."""
from itertools import product
from pathlib import Path
import unittest

from corner_grids import solve, certificate, verify, encode, verify_bits


class CornerGridTests(unittest.TestCase):
    def test_examples(self):
        examples=((41,41,4,5,83), (146,146,8,9,294), (1189,841,37,26,1036),
                  (80874,5102,221,341,5474), (269720,9396,407,628,9914),
                  (7474,721,55,61,1605), (11,11,2,3,20), (10,15,7,7,2))
        for A,B,a,b,n in examples:
            count,gs=solve(A,B,a,b)
            self.assertEqual(count,n)
            self.assertTrue(verify(A,B,a,b,n,gs))
            self.assertFalse(verify(A,B,a,b,n+1,gs))
            self.assertIsNone(certificate(A,B,a,b,n+1))
            self.assertIsNone(encode(A,B,a,b,n+1))
            for request in (1,n):
                self.assertTrue(verify(A,B,a,b,request,certificate(A,B,a,b,request)))
                self.assertTrue(verify_bits(A,B,a,b,request,encode(A,B,a,b,request)))

    def test_word(self):
        dims=(41,41,4,5)
        word=Path(__file__).with_name('corner-83.bits').read_text().strip()
        self.assertEqual(encode(*dims,83),word)
        self.assertTrue(verify_bits(*dims,83,word))
        self.assertFalse(verify_bits(*dims,84,word))
        for invalid in (None,True,word+'0',word[:-1],word[:-1]+'2','000'+word[3:],
                        '111'+word[3:],'011'+'0'*(len(word)-3),word.encode()):
            self.assertFalse(verify_bits(*dims,83,invalid))

    def test_invalid_records(self):
        g=(0,0,4,5,10,1)
        for gs in (None,0,{},[],[g]*5,[g,g],[g[:-1]],[[*g]],[(0,0,4,5,True,1)],
                   [(-1,0,4,5,1,1)],[(1,1,4,5,11,1)],[(0,0,4,5,0,1)],
                   [(1,0,5,5,4,4)],[(0,0,4,5,2**3000,1)]):
            self.assertFalse(verify(41,41,4,5,1,gs))
        for dims in ((True,12,2,5),(10,0,2,5),(2,11,2,-3),(2,7,1.5,3)):
            with self.assertRaises(ValueError):
                solve(*dims)

    def test_unusable_walls(self):
        for dims in ((1,999,2,3),(8,8,3,9),(8,8,12,12)):
            self.assertEqual(solve(*dims),(0,()))
            self.assertIsNone(certificate(*dims,1))

    def test_scaled_and_transposed(self):
        for g,turn,swap in product((1,7,2**201),(False,True),(False,True)):
            W,H=(841,1189) if turn else (1189,841)
            a,b=(26,37) if swap else (37,26)
            dims=(W*g+g-1,H*g+g//2,a*g,b*g)
            n,gs=solve(*dims)
            self.assertEqual(n,1036)
            self.assertTrue(verify(*dims,n,gs))
            self.assertTrue(verify_bits(*dims,n,encode(*dims,n)))

    def test_unbounded_growth(self):
        for bits in (4,61,191,601,1301):
            d=2**bits
            a,b=4*d,4*d+1
            P,Q=d**2+2,d+2
            W,H=P*a*b+d,Q*a*b+d
            n=W*H//(a*b)-d
            self.assertEqual(solve(W,H,a,b)[0],n)
            word=encode(W,H,a,b,n)
            self.assertTrue(verify_bits(W,H,a,b,n,word))
            self.assertFalse(verify_bits(W,H,a,b,n+1,word))
            self.assertLessEqual(len(word),3+4*(4*max(W,H).bit_length()+1))


if __name__=='__main__':
    unittest.main()

