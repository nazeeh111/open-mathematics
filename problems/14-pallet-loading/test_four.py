"""Test the short strips on the original five integers and both axes."""
from itertools import product
from math import gcd
from random import Random
import unittest

from classify import classify
from cyclic import Grid, verify_grids
from four import optimum, packing_bounds, verify_plan
from integer_height import integer_height, _place
from one_three import one_three
from period import fitting_height
from test_cyclic import replay
from two_three import two_three


def direct_scores(q,r,a,b):
    """Path sums by independent enumeration with repetitions."""
    f = [(i*b+r)//a for i in range(2*q+1)]
    g = [[],f]
    for k in range(2,6):
        g.append([max(f[i]+g[k-1][t-i] for i in range(t+1)) for t in range(2*q+1)])
    return g


def raw_one(q,N,g,D):
    scores = [g[3][q],g[4][q-1]+N-(2*D+1),g[4][q-3]+min(N,3*D)]
    if q>=4 and N==3*D+1:
        scores.append(g[5][q-4]+N)
    if q==3:
        scores.append(4*g[1][1]+N-2*(2*D+1))
    return q*N+max(scores)


class FourTests(unittest.TestCase):
    def test_exact_counts(self):
        # Includes both choices for shortening a cyclic block, all three
        # special constructions for the odd count, and strict obstructions.
        cases = [(37,30,3,8,45),(52,42,3,11,65),(63,42,3,11,80),
                 (81,27,5,7,62),(262,67,5,17,206),(367,66,7,17,203),
                 (830,113,12,29,269),(69,27,5,7,52),(187,47,5,12,145),
                 (159,38,7,10,85),(14,13,3,4,14),(38,27,5,7,28),
                 (27,27,5,7,20),(40,25,3,7,47),(11,10,2,3,18)]
        for W,H,a,b,n in cases:
            u,boxes = packing_bounds(W,H,a,b)
            self.assertEqual((u,optimum(boxes)),(n,n),(W,H,a,b))
            self.assertLessEqual(len(boxes),17)
            replay(self,W,H,a,b,n,boxes)
            for args in ((W,H,a,b),(7*H+5,7*W+1,7*b,7*a)):
                upper,witness = packing_bounds(*args)
                self.assertEqual(upper,n)
                self.assertTrue(verify_plan(*args,n,witness))
                self.assertFalse(verify_plan(*args,n+1,witness))
                self.assertEqual(classify(*args,n).result,"YES")
                self.assertEqual(classify(*args,n+1).result,"NO")

    def test_one_tile_ceiling(self):
        for W,H,a,b,n in [(16,16,3,5,16),(25,16,3,5,26),
                           (19,18,4,5,16),(24,19,3,5,30)]:
            u,boxes = packing_bounds(W,H,a,b)
            self.assertLessEqual(optimum(boxes),n)
            self.assertLessEqual(n,u)
            self.assertLessEqual(u-optimum(boxes),1)
            self.assertTrue(verify_plan(W,H,a,b,optimum(boxes),boxes))
            self.assertEqual(classify(W,H,a,b,n).result,"YES")
        self.assertEqual(classify(19,18,4,5,17).result,"NO")
        self.assertEqual(classify(16,16,3,5,17).result,"NO")

    def test_shorten(self):
        # Check the same certificate on four extremal rays of the cone
        # (x,lambda,a,t), allowing zeros for this linear identity.
        letters = ("UUURRRRRRRRRRRR","UURRRRRRRRRRRR","UDDRRRRRRRRRR",
                   "DDDRRRRRRRRR","UUURRRRRRRR","UUDRRRRRRR","UDDRURRRR",
                   "DDRRRRRR","UUURRRR","UURRRR","UDRRU","DRRR","UUU","UU","U")
        for x,lam,a,t in ((12,3,6,12),(12,4,6,12),(1,0,0,0),(1,0,0,1)):
            b = x+lam
            w,h = [x,x,b,x+a]*2,[b,b,t,b]*2
            boxes = [(sum(w[j:i+j]),sum(h[i:i+j]),w[i+j]-a*((i,j)==(2,1)),h[i+j])
                     for i,j in product(range(4),repeat=2)]
            for i,word in enumerate(letters):
                self.assertEqual(len(word),15-i)
                l,y,dx,dy = boxes[i]
                for j,code in enumerate(word,i+1):
                    r,z,_,e = boxes[j]
                    self.assertTrue(dict(R=l+dx<=r,U=y+dy<=z,D=z+e<=y)[code])
        b = Grid(0,0,3,11,3,1)
        blocks = (b,b,Grid(0,0,11,3,1,3),Grid(0,0,3,11,4,1))
        self.assertFalse(verify_grids(41,42,3,11,1,tuple(_place(blocks))))
        self.assertTrue(verify_grids(41,42,3,11,51,tuple(_place(blocks,True))))

    def test_other_orientations(self):
        rng = Random(332)
        seen = set()
        for _ in range(1000):
            a = rng.randrange(3,16)
            b = rng.randint(a+1,5*a)
            if gcd(a,b)!=1:
                continue
            q,r,D = rng.randint(3,10),rng.randrange(b),b//a
            W = q*b+r
            for j in range(4):
                h0 = (3*b-j*b+a-1)//a
                N = rng.randint(h0,((4-j)*b-1)//a)
                H = N*a+j*b
                # The low wall in these tests need not be the nominal H.
                u,plan = packing_bounds(W,H,a,b)
                self.assertTrue(0<=u-optimum(plan)<=1)
                self.assertTrue(verify_plan(W,H,b,a,optimum(plan),plan))
                if j==0:
                    g = integer_height(W,H,a,b)
                    self.assertIsNotNone(g)
                if j==1 and 2*(b%a)<a and (W>=4*b or (W-b)%a):
                    value,g = one_three(W,H,a,b)
                    wc = fitting_height(W,a,b)
                    scores = direct_scores(wc//b,wc%b,a,b)
                    raw = raw_one(wc//b,N,scores,D)
                    self.assertIn(raw-value,(0,1))
                    self.assertEqual(optimum(g),value)
                    self.assertTrue(verify_grids(W,H,a,b,value,g))
                    seen.add((j,value==raw))
                if j==2 and H<=W and (W-2*b)%a:
                    v,g = two_three(W,H,a,b)
                    self.assertIn(v-optimum(g),(0,1))
                    self.assertTrue(verify_grids(W,H,a,b,optimum(g),g))
                    seen.add((j,v==optimum(g)))
        self.assertEqual(len(seen),4)

    def test_huge(self):
        q = 3+2**1001
        for b,N in ((10,9),(10,7),(7,6),(7,5)):
            W,H = q*b+2,b+3*N
            args = W,H,3,b
            u,g = packing_bounds(*args)
            self.assertEqual(u,optimum(g))
            self.assertLessEqual(len(g),17)
            self.assertTrue(verify_plan(*args,u,g))
            self.assertFalse(verify_plan(*args,u+1,g))
        # At the excluded endpoint the API may use a run list.
        for b in (7,10):
            args = q*b+2,4*b,3,b
            u,g = packing_bounds(*args)
            self.assertTrue(verify_plan(*args,optimum(g),g))
            self.assertLessEqual(optimum(g),u)
        a = 2**520+1
        b = 2*a-1
        args = (2**850*b+3*a,2*b+3*a,a,b)
        n,g = packing_bounds(*args)
        self.assertTrue(verify_plan(*args,n-1,g))
        self.assertLessEqual(len(g),17)


if __name__ == "__main__":
    unittest.main()
