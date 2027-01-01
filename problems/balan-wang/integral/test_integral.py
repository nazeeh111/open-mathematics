"""Independent checks, including the small-height cases and failure paths."""
from copy import deepcopy
from fractions import Fraction as F
from math import comb
from pathlib import Path
import json
import tempfile
import unittest
import audit
import bounds
import construct
import directions


class ExactHeight(unittest.TestCase):
    def test_small(self):
        x = construct.attempt(3,101,4,7)
        self.assertEqual(x["rows"],[[6,1,1],[-1,4,0],[0,-1,4],[0,0,1],
                                   [1,-2,0],[1,-3,-1],[1,0,-3],[1,2,2]])
        self.assertEqual(audit.verify(x,True),7574)
        self.assertEqual(audit.stats(x["rows"]),(56,1,101,1))

    def test_multiples(self):
        x = construct.attempt(3,72,6,7)
        self.assertEqual(audit.stats(x["rows"]),(56,1,72,1))
        self.assertEqual(audit.stats([[2*a,b,c] for a,b,c in x["rows"]]),(56,2,144,2))
        z = [[28,3,3],[-1,333,0],[0,-1,333],[1,3,-2],[1,-1,-2],[1,-3,2],[1,1,2]]
        self.assertEqual(audit.stats(z),(35,6,3105894,2))

    def test_adjacent(self):
        for r,q,p in [(3,4,7),(3,14,23),(4,9,13),(4,30,41),(5,23,29)]:
            h = {4:101,14:1000,9:2048,30:100003,23:1000000}[q]
            x = construct.attempt(r,h,q,p)
            b = x["rows"][:r]
            self.assertEqual(audit.coordinates(b,x["rows"][r]),construct.prefix(b[0],q))
            self.assertLess(audit.verify(x),h*h)

    def test_default(self):
        for r,h in [(3,1000000),(4,10**9),(6,10**16+2027)]:
            q,p = construct.parameters(r,h)
            x = construct.attempt(r,h,q,p)
            self.assertLess(audit.verify(x),h*h)
            self.assertGreaterEqual(x["rows"][0][0]**2,256*r)
            self.assertLessEqual(16*r*p*p,q*q)

    def test_mutations(self):
        raw = construct.attempt(3,101,4,7)
        for k in range(8):
            data = deepcopy(raw)
            if k==0: data["height"] = 102
            if k==1: data["prime"] = 8
            if k==2: data["base"] += 2
            if k==3: data["rows"][0][1] = True
            if k==4: data["rows"][6] = data["rows"][5]
            if k==5: data["rows"][3][2] = 2
            if k==6: data["rows"][7][-1] += 7000
            if k==7: data["rows"] = data["rows"][:-1]
            with self.assertRaises(ValueError):
                audit.verify(data)
        with self.assertRaises(ValueError):
            audit.stats(raw["rows"]+[raw["rows"][0]])
        for args in [(3,101,4,6),(4,2048,2,2),(3,1,2,3),(3,101,4,101)]:
            with self.assertRaises(ValueError):
                construct.attempt(*args)

    def test_resume(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td)/"x.json"
            record = construct.attempt(3,72,6,7)
            construct.save(p,record)
            construct.save(p,record)
            with self.assertRaises(ValueError):
                construct.save(p,construct.attempt(3,101,4,7))
            self.assertEqual(record,json.loads(p.read_text()))

    def test_height(self):
        bounds.constants()
        self.assertEqual(bounds.best(4,4),(1,0,0,1))
        self.assertEqual(bounds.best(24,47),(7,24,330,330))
        self.assertEqual(bounds.best(4,1000),(492486,4,3,492486))
        self.assertEqual(bounds.ceil_sqrt(F(49)),7)
        self.assertEqual(bounds.ceil_sqrt(F(49)+F(1,10**99)),8)
        self.assertLess(bounds.PI,F(22,7))
        for args in [(False,5),(3,1)]:
            with self.assertRaises(ValueError):
                bounds.best(*args)

    def test_ball(self):
        # Squared ball volumes, recurrence with separate odd and even bases.
        vr = [F(1),F(4)]
        for k in range(2,35):
            vr.append(vr[-2]*(2*bounds.PI/k)**2)
            self.assertEqual(vr[k],bounds.ball_sq(k))
        for r in (2,3,4):
            for n in range(r,r+5):
                # Integer columns on the moment curve.
                a = [[j**i for i in range(r)] for j in range(n)]
                count,low,h,g = audit.stats(a)
                self.assertEqual(count,comb(n,r))
                self.assertGreaterEqual(h//g,bounds.best(r,n)[-1])
                self.assertEqual(low,g)

    def test_directions(self):
        self.assertEqual(directions.verify(),(5946,(55,1650,116)))
        self.assertFalse(directions.condition(6,1,1))
        self.assertEqual(audit.stats([[1,0],[0,1],[1,1],[1,-1]]),(6,1,2,1))


if __name__=="__main__":
    unittest.main()
