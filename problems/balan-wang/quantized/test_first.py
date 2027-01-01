from pathlib import Path
from fractions import Fraction as Q
import unittest
from first import first, fits
from cell import read
from saturation_audit import verify
from saturate import result

HERE = Path(__file__).resolve().parent


class FirstTests(unittest.TestCase):
    def test_endpoints(self):
        for name,expected in [("boundary",10),("resonant",9)]:
            data = read(HERE/(name+".json"))
            self.assertEqual(first(data)["first"],expected)
            self.assertEqual(first(data,expected)["first"],expected)
            self.assertIsNone(first(data,expected-1)["first"])
            with self.assertRaises(ValueError):
                first(data,False)
        # One pair exactly touches the signal sphere at L=9.
        data = read(HERE/"resonant.json")
        data.update(metric=[[54,36],[36,54]],metric_divisor=5)
        self.assertEqual(first(data)["first"],9)
        self.assertTrue(verify(data,result(data,9))[1])

    def test_rule(self):
        self.assertFalse(fits([[Q(9,4),Q(7,4)]],(1,-1),(1,1)))
        self.assertTrue(fits([[Q(9,4),Q(7,4)]],(3,-4),(1,1)))
        self.assertTrue(fits([[Q(2),Q(3)]],(3,-2),(1,1)))

    def test_grid(self):
        for u,v in [(1,1),(1,2),(3,1),(3,2),(2,-3),(3,4),(-4,1)]:
            x = {"rows":[[2,0],[0,3],[u,v]],"divisor":5}
            h = first(x,12)["first"]
            for L in ([h-1,h] if h else [12]):
                r = result(x,L)
                verify(x,r)
                self.assertEqual(r["saturated"],L==h)
        for v in [None,2,5]:
            x = {"rows":[[1,0,0],[0,1,0],[0,0,1],[1,1,1],[1,2,3]],"divisor":4}
            r = first(x,v)
            self.assertEqual(r["first"],first(x)["first"] if v is None else None)


if __name__=="__main__":
    unittest.main()
