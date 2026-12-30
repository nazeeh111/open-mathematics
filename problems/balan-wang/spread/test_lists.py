"""Exercise both design guarantees and the separate list checker."""
import copy
from fractions import Fraction
from itertools import combinations
from math import sin, pi, sqrt
import unittest

import lists
import check_list as checker
import list_examples as examples
from proof import determinant


class ListDesign(unittest.TestCase):
    def test_brackets(self):
        # The numerical comparison is auxiliary. Production code uses signs.
        for s in (1,2,3,4,9,17,30):
            for r in (2,3,5,9):
                a = lists.lower_sine(s,r)
                b = checker.sine_upper(s,r)
                self.assertLessEqual(a,b)
                self.assertLessEqual(b-a, Fraction(1,8*s*r))
                x = sin(pi/(2*s))
                self.assertTrue(float(a)-2e-15 <= x <= float(b)+2e-15)

    def test_residue_guarantee(self):
        for m, end in ((2,1),(2,2),(3,4)):
            n = 2*m-1
            allsets = list(map(list,combinations(range(n),m)))
            job = {'n':n,'m':m,'blocks':allsets[:end]}
            for r in (0,2):
                rec = lists.solve(job,r)
                checker.verify(job,rec,r)
                self.assertTrue(all(determinant([rec['rows'][i] for i in b]) % rec['prime']
                                    for b in allsets))

    def test_oblique_basis(self):
        # Here the failing signal is (0,1,0,0) and the first two columns
        # have nonzero inner product after rounding.
        job = {'n':127, 'm':4, 'blocks':[[56,64,65,69]]}
        rec = lists.solve(job)
        lo, hi = checker.verify(job, rec)
        self.assertGreater(lo, Fraction(1,16))
        self.assertLessEqual(hi, 1)

    def test_reject(self):
        job, sol = examples.read('cycle-5'), examples.read('design-5-4')
        checker.verify(job,sol,4)
        for attempt in ('residue','height','threshold','scale','prime','swap'):
            with self.subTest(attempt=attempt):
                s = copy.deepcopy(sol)
                if attempt == 'residue':
                    s['rows'][1][0] += 1
                if attempt == 'height':
                    s['rows'][1][0] += 10**9*s['prime']
                if attempt == 'threshold':
                    s['interval'] = [1,2,10**10]
                if attempt == 'scale':
                    s['resolution'] = 0
                if attempt == 'prime':
                    s['prime'] = 15
                if attempt == 'swap':
                    s['rows'].reverse()
                with self.assertRaises(ValueError):
                    checker.verify(job,s,4)
        for blocks in ([],[[0,1,2,3,True]],[[0,1,2,3,3]],
                       [[0,1,2,3,4]]*2, [[1,0,2,3,4]]):
            with self.assertRaises(ValueError):
                lists.solve(dict(job,blocks=blocks))

    def test_zero_pivot(self):
        for g in ([[5,1],[1,0]], [[4,2],[2,1]], [[0,1],[1,0]],
                  [[2,1,0],[1,2,1],[0,1,0]]):
            w = lists.failure(g)
            self.assertTrue(any(w))
            self.assertLessEqual(sum(b*sum(z*x for z,x in zip(w,row))
                                     for row,b in zip(g,w)), 0)
        self.assertIsNone(lists.failure([[4,2],[2,2]]))

    def test_rounding(self):
        for k in range(-21,22):
            for d in (1,3,5,7,9,50):
                v = lists.floor_normalized(k,32,d)
                self.assertLessEqual(v, k*32/sqrt(d))
                self.assertGreater(v+1, k*32/sqrt(d))

    def test_all_small_starts(self):
        for rec in ('cycle-5','cycle-9'):
            job = examples.read(rec)
            n,m,blocks = lists.inputs(job)
            self.assertEqual(len(blocks), n)
            self.assertEqual(len(blocks[0]), m)


if __name__=='__main__':
    unittest.main()
