"""Regression checks using integer data, including negative tests."""
from copy import deepcopy
from fractions import Fraction as F
from itertools import permutations
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest
import audit
import family
import solve

HERE = Path(__file__).resolve().parent
FOUR = {"rows":[[1,0],[0,1],[2,-1],[1,1]]}
THREE = {"rows":[[5,0],[0,-4],[7,3]]}
SEVEN = {"rows":[[1,i,i**2,i**3] for i in range(-3,4)]}


class ExchangeTests(unittest.TestCase):
    def test_conventions(self):
        power,k,v,n = audit.verify(THREE,solve.solve(THREE))
        self.assertEqual((power,k,v,n),(1,2,1,6))
        self.assertEqual(audit.verify(FOUR,solve.solve(FOUR))[-1],24)

    def test_permutation_expansion(self):
        for trial in (THREE,FOUR,SEVEN,family.example(103)):
            mat = trial["rows"]
            tab = audit.table(mat)
            ans = solve.volumes(mat)
            self.assertEqual(len(ans),len(tab))
            for key,num in ans.items():
                a = [mat[i] for i in solve.members(key,len(mat))]
                self.assertEqual(num,tab[frozenset(solve.members(key,len(mat)))])
                self.assertEqual(solve.det(a),-solve.det([a[1],a[0],*a[2:]]))

    def test_walk(self):
        for mat in [FOUR["rows"],SEVEN["rows"]]:
            arcs,_,_ = solve.graph(mat)
            n = len(mat)
            tour,cost,w = solve.optimum(n,arcs)
            for k in range(2,n+1):
                for t in permutations(range(n),k):
                    if t[0]!=min(t):
                        continue
                    q = F(1)
                    for i,j in zip(t,t[1:]+(t[0],),strict=True):
                        q *= arcs[i,j][0]
                    self.assertLessEqual(q**(len(tour)-1),cost**k)

    def test_long_cycle(self):
        # The potential calculation also works on other positive arc data.
        a = {(i,j):(F(7 if j==(i+1)%4 else 2),0)
             for i in range(4) for j in range(4) if i!=j}
        cycle,p,w = solve.optimum(4,a)
        self.assertEqual(len(cycle),5)
        self.assertEqual(p,7**4)

    def test_exact_family(self):
        family.check()
        for t in [100,101,1000,10**40]:
            data = family.example(t)
            p,k,v,_ = audit.verify(data,solve.solve(data))
            self.assertEqual(p*p,(3*t*t)**k)
            self.assertEqual(v,F(58*t*t-36*t+2,t-3))

    def test_rescale(self):
        factors = [1,3,-9,2**60,-3,7,2]
        a = family.example(171)
        b = {"rows":[[s*x for x in row] for s,row in zip(factors,a["rows"],strict=True)]}
        for row in b["rows"]:
            row[0] += 10**80*row[-1]
        self.assertEqual(audit.verify(a,solve.solve(a)),audit.verify(b,solve.solve(b)))

    def test_rounding(self):
        for a in [F(0),F(1,555),F(8**7),F(37**128,10**61),F(12,5)]:
            for k in (1,2,5,7,13):
                lo,hi = map(F,solve.root(a,k,17))
                self.assertLessEqual(lo**k,a)
                self.assertGreaterEqual(hi**k,a)
                self.assertLessEqual(hi-lo,F(1,10**17))

    def test_tamper(self):
        orig = solve.solve(SEVEN)
        for kind in range(10):
            record = deepcopy(orig)
            if kind==0:
                record["cycle"][0][1] = record["cycle"][0][0]
            if kind==1:
                record["power"][0] += 1
            if kind==2:
                record["value"][1] += 1
            if kind==3:
                record["opposite"][0] = record["opposite"][1]
            if kind==4:
                record["opposite"][3] = True
            if kind==5:
                record["gains"][0] = [10**80,1]
            if kind==6:
                record["gains"][0][0] = True
            if kind==7:
                record["cycle"] *= 2
            if kind==8:
                record["extra"] = False
            if kind==9:
                record["cycle"][0][2] = record["cycle"][0][2][:-1]
            with self.subTest(case=kind),self.assertRaises(ValueError):
                audit.verify(SEVEN,record)

    def test_bad_input(self):
        rec = solve.solve(FOUR)
        for bad in [None,{},{"rows":[]},{"rows":[[1,2],[2,1]]},
                    {"rows":[[1,0],[0,1],[True,1]]},
                    {"rows":[[1,1],[2,2],[3,0],[0,1]]}]:
            with self.assertRaises(ValueError):
                solve.solve(bad)
            with self.assertRaises(ValueError):
                audit.verify(bad,rec)

    def test_record_types(self):
        import bench
        src = json.loads((HERE/"records/random-7.json").read_text())
        self.assertTrue(bench.same(src,deepcopy(src)))
        for bad in [True,1.0]:
            r = deepcopy(src)
            self.assertEqual(r["cycle"][0][0],1)
            r["cycle"][0][0] = bad
            self.assertFalse(bench.same(src,r))

    def test_output(self):
        with TemporaryDirectory() as tmp:
            a = Path(tmp)/"trial"/"data.json"
            rec = solve.solve(THREE)
            solve.save(a,rec)
            solve.save(a,rec)
            with self.assertRaises(ValueError):
                solve.save(a,solve.solve(FOUR))
            self.assertEqual(json.loads(a.read_text()),rec)


if __name__=="__main__":
    unittest.main()
