"""Adversarial tests for the two list calculations and the slope correction."""
from copy import deepcopy
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import unittest

import audit
import compact
import verify

BASE = Path(__file__).resolve().parent
TRIANGLE = {"rows":[[1,0],[0,1],[1,1]]}
FIVE = {"rows":[[1,i,i*i] for i in range(-2,3)]}


class Simultaneous(unittest.TestCase):
    def test_determinants(self):
        for row in ([[2,1,1],[3,-1,7],[1,2,7]],[[0,0,7],[2,1,4],[8,5,2]],
                    [[1,1,4],[1,1,4],[7,2,1]]):
            self.assertEqual(verify.determinant(row),compact.det(row))

    def test_logs(self):
        for a,b in product(range(1,21),repeat=2):
            x = F(a,b)
            lo,hi = verify.log2_bounds(x,8)
            self.assertLessEqual(F(2)**lo,x**256)
            self.assertLessEqual(x**256,F(2)**hi)
            self.assertLessEqual(hi-lo,2)
            self.assertGreaterEqual(F(2)**hi,x**256)
            self.assertGreaterEqual(audit.log_upper(x)*256,lo)

    def test_large_logs(self):
        for j in [-13000,-1,0,1,16000]:
            x = F(2)**j
            self.assertEqual(verify.log2_bounds(x,52),(j<<52,j<<52))
            self.assertEqual(audit.log_upper(x),j)
        for b in (8,32,48,256):
            for x in (F(3,7),F(49,9),F(2)-F(1,2**500)):
                l,h = verify.log2_bounds(x,b)
                self.assertLessEqual(h-l,2)
                a,c = verify.log2_bounds(x,b+7)
                self.assertTrue(l*128<=c and a<=128*h)

    def test_uniform_triangle(self):
        t = dict(TRIANGLE,weights=[1,1,1],dual=[[[0,1],1]])
        p = compact.solve(TRIANGLE,t)
        v = verify.verify(TRIANGLE,p)
        self.assertEqual((v["balanced"],v["saving"],v["distinct"]),(True,0,3))

    def test_arbitrary_gains(self):
        rec = compact.solve(FIVE)
        r = verify.verify(FIVE,rec)
        self.assertTrue(r["balanced"])
        contacts = rec["contacts"]
        a = FIVE["rows"]
        b = list(combinations(range(5),3))
        d = {k:verify.determinant([a[i] for i in k])**2 for k in b}
        for w in product((1,16,81),repeat=5):
            vals = {k:y*prod(w[i] for i in k) for k,y in d.items()}
            t = sum(vals.values())
            z = min(vals[tuple(p["block"])] for p in contacts)
            self.assertGreaterEqual(t,F(2)**(r["saving"]//1)*len(b)*z)

    def test_incomplete_law(self):
        rec = compact.solve(FIVE)
        rec["contacts"] = rec["contacts"][:1]
        r = verify.verify(FIVE,rec)
        self.assertFalse(r["balanced"])
        self.assertLess(r["saving"],0)

    def test_tiny_slope(self):
        data = json.loads((BASE.parent/"orbits/unit/random-4.json").read_text())
        rec = json.loads((BASE/"records/random-4-fitted.json").read_text())
        for p in rec["contacts"]:
            p["mass"] *= 1<<90
        rec["contacts"][0]["mass"] += 1
        res = verify.verify(data,rec)
        self.assertFalse(res["balanced"])
        self.assertGreater(res["saving"],7)

    def test_several_fields(self):
        rec = compact.solve(TRIANGLE)
        for k,r in enumerate(rec["contacts"]):
            r["weights"] = [1+int(i==k) for i in range(3)]
        result = verify.verify(TRIANGLE,rec)
        self.assertEqual(result["fields"],3)
        self.assertLessEqual(result["saving"],0)

    def test_full_rank_only(self):
        data = {"rows":[[1,0],[1,0],[0,1]]}
        rec = {"format":"uniform-volume-1","contacts":[
            dict(block=[0,2],weights=[1]*3,mass=1),
            dict(block=[1,2],weights=[1]*3,mass=1)]}
        out = verify.verify(data,rec)
        self.assertTrue(out["balanced"])
        rec["contacts"][1]["block"] = [0,1]
        with self.assertRaises(ValueError):
            verify.verify(data,rec)

    def test_malformed(self):
        good = compact.solve(TRIANGLE)
        for name,value in (("weights",[1,0,1]),("mass",False),("block",[0,0]),
                           ("block",[True,2]),("wrong",True),("weights",[1,1])):
            p = deepcopy(good)
            p["contacts"][0][name] = value
            with self.subTest(field=name),self.assertRaises(ValueError):
                verify.verify(TRIANGLE,p)
        good["contacts"] += good["contacts"]
        with self.assertRaises(ValueError):
            verify.verify(TRIANGLE,good)

    def test_decomposition_and_cost(self):
        a = FIVE["rows"]
        law = {b:F(1,10) for b in combinations(range(5),3)}
        cost = lambda: sum(p*compact.det([a[i] for i in b])**2 for b,p in law.items())
        before = cost()
        compact.compress(a,[1]*5,law)
        self.assertLessEqual(len(law),5)
        self.assertLessEqual(cost(),before)
        self.assertEqual(sum(law.values()),1)
        for i in range(5):
            self.assertEqual(sum(p for b,p in law.items() if i in b),F(3,5))

    def test_on_face(self):
        a = FIVE["rows"]
        for i in range(5):
            other = [j for j in range(5) if j!=i]
            for m in range(1,4):
                req = other[:m]
                b = compact.mean_block(a,[1]*5,req,other,0)
                values = {k:compact.det([a[j] for j in k])**2
                          for k in combinations(other,3) if set(req)<=set(k)}
                self.assertLessEqual(values[b]*len(values),sum(values.values()))

    def test_permuted_pivots(self):
        a = [[i**3,-i,i**4,-1,i*i] for i in range(-4,5)]
        w = [1,3,5,99,7,81,4,41,23]
        for forced in ([4],[4,1,6],[1,4,6],[2,3,6,0],[]):
            allowed = sorted(set(range(8))|set(forced))
            b = compact.mean_block(a,w,forced,allowed,0)
            d = {c:verify.determinant([a[i] for i in c])**2*prod(w[j] for j in c)
                 for c in combinations(allowed,5) if set(forced)<=set(c)}
            self.assertLessEqual(d[b]*len(d),sum(d.values()))

    def test_wrong_input(self):
        for data in (None,{},{"rows":[[0,0],[0,1],[2,1]]}):
            with self.assertRaises(ValueError):
                verify.verify(data,{})
        with self.assertRaises(ValueError):
            compact.solve(FIVE,TRIANGLE)
        with self.assertRaises(ValueError):
            compact.solve(TRIANGLE,moves=-1)

    def test_existing_record(self):
        r = compact.solve(FIVE)
        with TemporaryDirectory() as tmp:
            p = Path(tmp)/"saved.json"
            compact.save(r,p)
            old = p.read_bytes()
            compact.save(r,p)
            with self.assertRaises(ValueError):
                compact.save({},p)
            self.assertEqual(p.read_bytes(),old)


if __name__=="__main__":
    unittest.main()
