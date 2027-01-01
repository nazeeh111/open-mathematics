from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import unittest
from check_middle import verify
import middle
import family
import solve


class Middle(unittest.TestCase):
    def test_graph(self):
        for m in range(2,7):
            for n in [2*m-1,2*m]:
                ds = middle.distances(n)
                vertices = [frozenset(t) for t in combinations(range(n-2),m-1)]
                t = vertices[0]
                for u in vertices:
                    self.assertTrue(t==u or len(t-u) in ds or
                                    any(len(v-u) in ds and len(v-t) in ds for v in vertices))

    def test_small(self):
        samples = [family.example(1000),{"rows":[[1,j] for j in range(3)]},
                   {"rows":[[1,j] for j in range(4)]},
                   {"rows":[[1,j,j*j] for j in range(6)]},
                   {"rows":[[1,j,j*j,j**3] for j in range(8)]}]
        for sample in samples:
            n = len(sample["rows"])
            exact = solve.solve(sample)
            d = len(exact["cycle"])
            q = F(*exact["power"])
            for anchor in [None,*range(n)]:
                result = middle.search(sample,anchor)
                w,t = verify(sample,result)
                self.assertLessEqual(w**d,q*q)
                self.assertLessEqual(q,t**d)

    def test_bad(self):
        a = family.example(120)
        r = middle.search(a,2)
        for k in range(7):
            u = deepcopy(r)
            if k==0:
                u["anchor"] = False
            if k==1:
                u["edge"][2] = [0,0,0]
            if k==2:
                u["maximum"][1] += 1
            if k==3:
                u["spread"][0] += 1
            if k==4:
                u["squared_gains"][1] = [1,10**120]
            if k==5:
                u["edge"][0] = True
            if k==6:
                u["squared_gains"] = None
            with self.subTest(case=k),self.assertRaises(ValueError):
                verify(a,u)


if __name__=="__main__":
    unittest.main()
