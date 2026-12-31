"""Read signed wall instances as five integers and replay the opening figure."""

from dataclasses import asdict
from json import dumps
from unittest import TestCase, main

from classify import classify
from effective import decide
from packing_readers import sweeps, inverse_tests
from prefix_sweeps import assess, Parameters
from half_reader import length_parameters
from other_side import negative


class SweepTests(TestCase):
    def test_figure(self):
        A,B,a,b,n = 314,142,7,11,579
        result = assess(A,B,a,b,n)
        self.assertIs(result.answer,True)
        self.assertEqual(result.optimum,n)
        self.assertEqual(result.proof,"prefix sweep")
        cells = set()
        for k in range(n):
            x,y,w,h = result.tile(k)
            self.assertIn((w,h),((a,b),(b,a)))
            self.assertTrue(0<=x<=A-w and 0<=y<=B-h)
            for i in range(x,x+w):
                for j in range(y,y+h):
                    self.assertNotIn((i,j),cells)
                    cells.add((i,j))
        self.assertEqual([(i,j) for i in range(A) for j in range(B) if (i,j) not in cells],
                         [(76,65),(97,87),(195,32),(216,54),(237,76)])
        with self.assertRaises(IndexError):
            result.tile(n)
        for k in (0,1,n//2,n-1):
            x,y,w,h = result.tile(k)
            self.assertEqual(assess(5*A+2,5*B+4,5*b,5*a,n).tile(k),
                             (5*x,5*y,5*w,5*h))

    def test_paper_examples(self):
        for A,B,a,b,capacity in ((314,142,7,11,579),
                                 (8574,8529,49,52,28699),
                                 (141783,141639,148,151,898603),
                                 (423723,423471,259,265,2614327),
                                 (331475,294176,143,175,3896583)):
            for spec in ((A,B,a,b),(7*B+6,7*A+1,7*b,7*a)):
                for n in (capacity,capacity+1):
                    args = spec+(n,)
                    ok = n==capacity
                    result = assess(*args)
                    self.assertEqual(result.optimum,capacity)
                    self.assertIs(sweeps(*args)[0],ok)
                    if spec[0]==A:
                        shared = classify(*args)
                        self.assertEqual(shared.result,"YES" if ok else "NO")
                        dumps(asdict(shared))
                        self.assertIs(decide(*args),ok)

    def test_inverse(self):
        for a,b,t,p,q in ((13,15,10,2,2),(17,19,14,2,2),
                          (2**124+1,2**124+3,2**66,2**33,2**33)):
            W,H = length_parameters(a,b,t,p,q)
            top = W*H//(a*b)
            for spec in ((W,H,a,b),(3*H+1,3*W+2,3*b,3*a)):
                for n in (top-1,top,top+1):
                    ok,_,data = inverse_tests(*spec,n)
                    self.assertEqual(data[:5],(a,b,t,p,q))
                    self.assertIs(ok,n<=data[-1])
        # An upper bound without a matching construction proves no lower bound.
        a,b,t=15,13,7
        _,_,W,H = negative(a,b,t,0,0)
        top = W*H//(a*b)
        self.assertFalse(inverse_tests(W,H,a,b,top)[0])
        self.assertIsNone(inverse_tests(W,H,a,b,top-1))

    def test_unclassified(self):
        for t in range(2,40):
            c = Parameters(49,51,t,-1,-1,2,2)
            args = c.W,c.H,c.a,c.b,c.count
            if assess(*args).answer is None:
                self.assertIsNone(sweeps(*args))
                self.assertIs(sweeps(*args[:4],c.count-1)[0],True)
                return
        self.fail("no intermediate board exercised")


if __name__=="__main__":
    main()
