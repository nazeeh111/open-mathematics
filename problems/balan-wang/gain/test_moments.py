"""Regression cases for the local deletion and angular identities."""
import json
from math import comb
from pathlib import Path
import unittest

from check_moments import check, upper_root, Q


class Moments(unittest.TestCase):
    def test_planes(self):
        a = [[1, i, i*i] for i in [-4, -1, 0, 3, 5, 6, 13]]
        for rows in (a, [[x*2**i for x in row] for i, row in enumerate(reversed(a))]):
            # Both orders on the matrix and its orthogonal complement.
            c = check(rows)
            self.assertEqual(c['blocks'], 35)
            self.assertEqual(c['planes'], 2*(7+21))
            self.assertEqual(c['terms'], 2*(7*6*5+21*5*4))

    def test_program_data(self):
        f = Path(__file__).resolve().parents[1]/'certificates/frames/m4.json'
        self.assertEqual(check(json.loads(f.read_bytes())['rows']),
                         dict(blocks=35, planes=56, terms=1260))

    def test_malformed(self):
        a = [[1, -1], [1, 0], [1, 1], [1, 2]]
        for bad in (a[:3], [], a+[a[0]], a+[[0, 0]], a+[[True, 3]], a+[[1, 1, 1]]):
            with self.subTest(bad=bad), self.assertRaises(ValueError):
                check(bad)
        self.assertEqual(check(a)['blocks'], comb(4, 2))

    def test_rounding(self):
        for q in (Q(0), Q(1), Q(1, 13), Q(1, 10**19), Q(115, 116)):
            x = upper_root(q, 2)
            self.assertGreaterEqual(x*x, q)
            self.assertTrue(x == 0 or (x-Q(1, 10**8))**2 < q)
