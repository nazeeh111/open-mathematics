"""Independent literal expansion on small boards and original-family replays."""

from itertools import combinations, product
from pathlib import Path
from json import loads
import unittest

from peak_binary import decide, decode, encode, maximum_length, verify, witness
import central_hits


def local_data():
    return loads(Path(central_hits.__file__).with_name("board-26.json").read_text())


def expansion(data, code):
    A, B, a, b, n = data
    cells = set()
    count = 0
    for x, y, w, h in decode(A, B, code):
        if x+w > A or y+h > B:
            return False
        choices = [(u,v) for u,v in ((a,b),(b,a)) if not w % u and not h % v]
        if not choices:
            return False
        u,v = choices[0]
        for i,j in product(range(x,x+w,u),range(y,y+h,v)):
            pos = set(product(range(i,i+u),range(j,j+v)))
            if cells.intersection(pos):
                return False
            cells.update(pos)
            count += 1
    return n <= count


class BinaryTests(unittest.TestCase):
    def test_original(self):
        rec = local_data()
        A,B,a,b,n = rec["board"]
        self.assertEqual((A,B,a,b,n),(2860598462502,411563,19,27438,2258328796833))
        code = encode(A,B,rec["grids"])
        self.assertEqual(len(code),maximum_length(A,B))
        self.assertEqual(len(code),3177)
        self.assertEqual(code,witness(A,B,a,b,n-1))
        self.assertIsNone(witness(A,B,a,b,n))
        self.assertIs(decide(A,B,a,b,n-1),True)
        self.assertIs(decide(A,B,a,b,n),False)
        self.assertTrue(verify(A,B,a,b,n-1,code))
        self.assertFalse(verify(A,B,a,b,n,code))
        self.assertEqual(decode(A,B,code),
                         tuple((x,y,u*c,v*r) for x,y,u,v,c,r in rec["grids"]))

    def test_small_literal(self):
        # Every nonempty integer box on a 4 by 3 board.
        A,B = 4,3
        boxes = [(x,y,1,1,w,h)
                 for x in range(A) for y in range(B)
                 for w in range(1,A-x+1) for h in range(1,B-y+1)]
        for pair in combinations(boxes,2):
            code = encode(A,B,pair)
            for a,b,n in product((1,2),(2,3),(1,2,5)):
                data = (A,B,a,b,n)
                self.assertEqual(verify(*data,code),expansion(data,code),(data,pair))

    def test_outside(self):
        for data in ((7522,878,19,59,1),(7522,878,59,19,1)):
            self.assertIs(decide(*data),True)
        for data in ((7522+1,878,19,59,1),(7522,878+1,19,59,1),
                     (7522,878,18,59,1),(7522,878,19,60,1),
                     (7522+59,878,19,59,1),(7522-19*59,878,19,59,1),
                     (128*40-30,15*40-7,19,40,1),(1,1,1,1,1)):
            self.assertIsNone(decide(*data))
            self.assertIsNone(witness(*data))
        # The verifier is sound on other boards too.
        grid = (0,0,2,3,5,4)
        self.assertTrue(verify(10,12,3,2,20,encode(10,12,[grid])))

    def test_invalid(self):
        data = (11,10,6,4,4)
        tile = (0,0,6,4,1,1)
        one = encode(11,10,[tile])
        same = encode(11,10,[tile,tile])
        self.assertFalse(verify(11,10,6,4,2,same))
        self.assertTrue(verify(11,10,6,4,1,one))
        for code in ("",None,True,["0"],"00000",one[:-1],one+"0",
                     "11111"+"0"*496,"00001"+"1"*16,
                     one.replace("1","\N{FULLWIDTH DIGIT ONE}")):
            self.assertFalse(verify(11,10,6,4,1,code))
        with self.assertRaises(ValueError):
            encode(11,10,[tile]*27)
        with self.assertRaises(ValueError):
            encode(11,10,[(6,0,6,4,1,1)])
        for x in (0,-1,True,3.0):
            for i in range(5):
                case = list(data)
                case[i] = x
                self.assertFalse(verify(*case,one))
                with self.assertRaises(ValueError):
                    decide(*case)

    def test_restore(self):
        # Wall and tile orders, nonzero wall remainders, very large input.
        cases = product((3,4,1444,2**257+5,2**4096+9),
                        (128,147,104256814,128+19*2**2048),
                        (1,11,2**137), (False,True), (False,True))
        for d,Q,g,flip,swap in cases:
            a,b = 19,19*d+2
            W,H = Q*b-30,15*b-7
            n = W*H//(a*b)
            A,B = (H,W) if flip else (W,H)
            u,v = (b,a) if swap else (a,b)
            data = (g*A+g-1,g*B+g//2,g*u,g*v)
            grids = central_hits.grids26(*data)
            # grids26 uses the normalized coordinates in the original axis order.
            physical = [(g*x, g*y, g*u, g*v, c, r) for x,y,u,v,c,r in grids]
            code = encode(*data[:2],physical)
            self.assertEqual(len(code),maximum_length(*data[:2]))
            self.assertTrue(verify(*data,n-1,code),(d,Q,g,flip,swap))
            self.assertFalse(verify(*data,n,code))
            self.assertIs(central_hits.decide(*data,n),False)
            self.assertEqual(code,witness(*data,n-1))
            self.assertIs(decide(*data,n-1),True)
            self.assertIs(decide(*data,n),False)
            self.assertIsNone(witness(*data,n))


if __name__ == "__main__":
    unittest.main()
