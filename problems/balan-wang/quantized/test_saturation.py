"""Checks for the equality test, including strict boundaries and a sphere contact."""
from copy import deepcopy
from fractions import Fraction as F
from pathlib import Path
import unittest
import saturate as s
from saturation_audit import verify


HERE = Path(__file__).resolve().parent


class SaturationTest(unittest.TestCase):
    def test_first_grids(self):
        for stem,first,h in [("boundary",10,[67,4]),("resonant",9,[30,1])]:
            d = s.read(HERE/(stem+".json"))
            for L in [1,4,first-1,first,first+1]:
                r = s.result(d,L)
                self.assertEqual(r["saturated"],L>=first)
                self.assertEqual(r["H_squared"],h)
                closed,hits = verify(d,r)
                if stem=="boundary" and L==4:
                    self.assertEqual((closed,hits),(1,0))

    def test_validation(self):
        x = s.read(HERE/"resonant.json")
        for change in [{"divisor":True},{"metric_divisor":0},{"metric":[[1,0],[0,0]]},
                       {"metric":[[1,0],[1,1]]},{"metric":[[1,0],[0,1]]},
                       {"rows":[[1,0],[0,1],[1,0]]}]:
            with self.assertRaises(ValueError):
                s.result(dict(x,**change),3)
        with self.assertRaises(ValueError):
            s.result(x,True)
        r = s.result(x,9)
        for i in range(6):
            v = deepcopy(r)
            if i==0: v["closed_candidates"] -= 1
            if i==1: v["H_squared"][0] += 1
            if i==2: v["witness"]["center"][0] = False
            if i==3: v["witness"]["plus"] = [[0,1],[0,1]]
            if i==4: v["saturated"] = 1
            if i==5: v["witness"] = None
            with self.assertRaises(ValueError):
                verify(x,v)

    def test_euclidean(self):
        for x in [{"rows":[[5,0],[0,5],[3,4]],"divisor":5},
                  {"rows":[[1,0],[0,1],[1,1]],"divisor":2},
                  {"rows":[[1,0,0],[0,1,0],[0,0,1],[1,1,1],[1,2,3]],"divisor":4}]:
            for L in [1,3,4]:
                verify(x,s.result(x,L))

    def test_inward_boundary(self):
        e = s.eye(2)
        # At a contact of the norm ball, a direction allowed by only
        # weak lower faces does not need to move. An active upper
        # face forces a strictly inward change.
        self.assertEqual(s.direction(e,e,5,[3,4],[3,4]),(F(0),F(0)))
        x = (F(3,2),F(2))
        g = [[F(4),0],[0,F(4)]]
        v = s.direction(e,g,5,[1,2],x)
        self.assertIsNotNone(v)
        self.assertLess(s.dot(v,s.apply(g,x)),0)


if __name__=="__main__":
    unittest.main()
