"""Exact tests for the least-squares threshold calculation."""
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path
import random
import unittest

import amplify
import check_amplify

BASE=Path(__file__).resolve().parents[1]/'certificates'


class AmplificationTests(unittest.TestCase):
    def test_small(self):
        source=dict(format='bw-direction-v1',rows=[[1,0],[1,2],[1,-2]])
        rec=amplify.estimate(source)
        self.assertTrue('3 bases' in check_amplify.verify(rec))
        expected=Fraction(55,7)
        self.assertLessEqual(Fraction(rec['lo'],rec['den'])**2,expected)
        self.assertLess(expected,Fraction(rec['hi'],rec['den'])**2)
        self.assertEqual(rec['witness'],[1,2])
        for patch in [dict(witness=[0,1]),dict(witness=[True,2]),dict(lo=1.0),
                      dict(hi=rec['lo'],lo=0),dict(lo=rec['hi'],hi=rec['hi']+1)]:
            with self.assertRaises(ValueError):
                check_amplify.verify(dict(rec,**patch))
        for rows in [[[1,0],[1,0],[0,1]],[[1,0],[0,0],[0,1]]]:
            with self.assertRaises(ValueError):
                amplify.estimate(dict(source,rows=rows))

    def test_rounding(self):
        rng=random.Random(831)
        for n in range(3,9,2):
            m=(n+1)//2
            for r in range(25):
                rows=[[rng.randrange(-7,8) for _ in range(m+2)] for _ in range(n)]
                gram=[[sum(u*v for u,v in zip(x,y,strict=True))-int(i==j)*r
                       for j,y in enumerate(rows)] for i,x in enumerate(rows)]
                want=next((b for b in combinations(range(n),m)
                           if not check_amplify.positive_definite(amplify.block(gram,b))),None)
                for bits in [2,6,88]:
                    self.assertEqual(amplify.first_failure(gram,m,bits),want)

    def test_winner_directions(self):
        data=json.loads((BASE/'frames/m4.json').read_text())
        got=amplify.estimate(data)
        self.assertEqual(got['lo'],1076912450)
        self.assertEqual(got['hi'],1076912451)
        self.assertIn('35 bases',check_amplify.verify(got))
        rec=json.loads((BASE/'amplification/m4.json').read_text())
        self.assertTrue(amplify.identical(got,rec))

    def test_vandermonde(self):
        for m in range(2,5):
            rows=[[i**j for j in range(m)] for i in range(1,2*m)]
            rec=amplify.estimate(dict(format='bw-direction-v1',rows=rows),digits=12)
            check_amplify.verify(rec)


if __name__=='__main__':
    unittest.main()
