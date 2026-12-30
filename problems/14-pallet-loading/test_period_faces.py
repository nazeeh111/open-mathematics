"""Column constructions, prescribed split boundaries and exact facet counts."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd
import unittest

import period_faces as faces
from sample_split import fits
from scale_facets import polygon


class PeriodFaces(unittest.TestCase):
    def test_fibonacci(self):
        f = [0,1]
        for _ in range(70):
            f.append(f[-2]+f[-1])
        for m in (4,6,8,12,24,40,70):
            a,b = f[m:m+2]
            for h in (4,5):
                W,H = a*b-1,h*a*b
                args = W,H,a,b
                path = faces.edges(*args)
                self.assertEqual(len(path),m-1)
                self.assertEqual(path[-1],faces.Edge(a-1,1,0,1,1))
                system = polygon(*args)
                self.assertEqual(len(system.rows),m-2)
                bad = []
                for e in path:
                    self.assertLessEqual(e.p,b)
                    self.assertLessEqual(e.q,a)
                    k = b*(h*e.j+2*e.q*e.length)
                    l = a*(h*e.i-2*e.p*e.length)
                    self.assertTrue(system.allows(k,l))
                    val,gs = faces.status(*args,k+l,k)
                    self.assertEqual(val,"YES")
                    self.assertTrue(faces.verify(*args,k+l,k,gs))
                    k,l = (k,l+1) if e.q else (k+1,l)
                    bad.append((k,l))
                    self.assertFalse(system.allows(k,l))
                for (k,l),(x,y) in combinations(bad,2):
                    self.assertTrue(system.allows(Q(k+x,2),Q(l+y,2)))
                if m==6 and h==4:
                    self.assertEqual(bad,[(26,369),(104,305),(234,177),(338,65),(365,16)])

    def test_small_heights(self):
        for a in range(1,8):
            for b in range(a+1,12):
                if gcd(a,b)>1:
                    continue
                for W in range(b,4*b+1):
                    for h in (2,3):
                        H = h*a*b
                        rows = faces.edges(W,H,a,b)
                        bad = []
                        for e in rows:
                            k = b*(h*e.j+e.q*e.length)
                            l = a*(h*e.i-e.p*e.length)
                            c = (a*e.p>b*e.q)-(a*e.p<b*e.q)
                            k,l = k+c,l-c+(c==0)
                            self.assertTrue(min(k,l)>=0)
                            self.assertLess(faces._slack(e,H,a,b,k,l),0)
                            bad.append((k,l))
                        for (k,l),(x,y) in combinations(bad,2):
                            for e in rows:
                                self.assertGreaterEqual(faces._slack(e,2*H,a,b,k+x,l+y),0)
        self.assertEqual([min(9-k,(24-2*k)//3) for k in range(10)],
                         [(69-7*k)//8 for k in range(10)])

    def test_classification(self):
        for a,b in ((1,4),(2,3),(3,4),(3,5),(5,7)):
            for h in (1,2,4):
                H = h*a*b
                for W in (b,b+1,2*b,3*b+1):
                    args = W,H,a,b
                    path = faces.edges(*args)
                    for k in range(h*b*(W//b)+1):
                        bound = min((H*r.rhs-r.p*a*k)//(b*r.q) for r in path if r.q)
                        for l in range(max(0,bound-2),bound+2):
                            n = k+l
                            if not n:
                                continue
                            val,gs = faces.status(*args,n,k)
                            self.assertEqual(val!="NO",fits(*args,n,k),(*args,n,k))
                            if val=="YES":
                                self.assertTrue(faces.verify(*args,n,k,gs))
                                self.assertLessEqual(len(gs),8)
                                self.assertTrue(faces.verify(W*5+4,H*5+1,b*5,a*5,n,k,gs))
                            if any(H*r.rhs==r.p*a*k+r.q*b*l for r in path):
                                self.assertNotEqual(val,"UNKNOWN")

    def test_large_boundary(self):
        a = 2**1601-1
        b = a+1
        h = 2**2027+3
        p = a*b
        args = p,h*p,a,b,h*p
        for k in (0,p,3*p,(h-1)*p,h*p):
            val,gs = faces.status(*args,k)
            self.assertEqual(val,"YES")
            self.assertTrue(faces.verify(*args,k,gs))
            self.assertLessEqual(len(gs),4)
            if k<args[-1]:
                self.assertEqual(faces.status(*args,k+1),("NO",()))
                self.assertFalse(faces.verify(*args,k+1,gs))

    def test_interior(self):
        for h in (1,2,17,1 << 1500):
            args = 9,12*h,3,4,9*h-1,4
            self.assertTrue(fits(*args))
            self.assertEqual(faces.status(*args),("UNKNOWN",()))
        self.assertRaises(ValueError,faces.edges,9,11,3,4)
        self.assertRaises(ValueError,faces.status,9,12,3,4,8,True)
        self.assertRaises(ValueError,faces.status,9,12,3,4,8,9)


if __name__ == "__main__":
    unittest.main()
