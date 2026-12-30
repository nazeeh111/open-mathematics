"""Regression tests for the linear list and the displaced midpoint examples."""
from fractions import Fraction as Q
from itertools import combinations
import unittest

from scale_facets import polygon, equivalences
import scale_bounds as base
import equivalent_scales as rev


class Facets(unittest.TestCase):
    def test_examples(self):
        for args in ((8,5,1,3), (164,135,7,23), (109,109,12,7), (24,22,3,5),
                     (1189,841,37,26), (18,18,3,3), (39,15,4,5)):
            for flag, module in ((False, base), (True, rev)):
                system = polygon(*args, reversible=flag)
                count = args[0]*args[1]//(args[2]*args[3])
                for n in (1, 2, count-1, count, count+1):
                    self.assertEqual(system.orientations(n), module.orientations(*args,n))
                for row in system.rows:
                    self.assertEqual(row, base.inequality(*args, row.scale))
                for direction in (False, True):
                    pairs = sorted((r.scale.ratios() for r in system.rows
                                    if r.scale.reverse == direction),
                                   key=lambda t: (t[0], -t[1]))
                    self.assertTrue(all(u >= w for (_,u),(_,w) in zip(pairs,pairs[1:])))

    def test_midpoints(self):
        for m in (4, 6, 10, 20, 36, 68, 136):
            f = [0, 1]
            for _ in range(m):
                f.append(f[-1]+f[-2])
            a, b = f[m:m+2]
            system = polygon(a*b-1, 4*a*b, a, b)
            vertices = [(4*b*f[2*i], 4*a*(b-f[2*i+1])) for i in range(m//2)]
            self.assertTrue(all(system.allows(*v) for v in vertices))
            outside = [((k+x)//2, (l+y)//2+1)
                       for (k,l),(x,y) in zip(vertices, vertices[1:])]
            self.assertGreaterEqual(len(system.rows), len(outside))
            for k,l in outside:
                self.assertFalse(system.allows(k,l))
                self.assertLessEqual(k, system.caps[0])
                self.assertLessEqual(l, system.caps[1])
            for (k,l),(x,y) in combinations(outside, 2):
                self.assertTrue(system.allows(Q(k+x,2),Q(l+y,2)))

    def test_open_domain(self):
        for args, raw, keep in (((260,286,17,21),26,7), ((1129,2065,58,76),25,10),
                                ((8,5,1,3),18,3), ((164,135,7,23),24,6)):
            W, H, a, b = args
            self.assertEqual(len(list(rev._closure(*args))), raw)
            strict = equivalences(*args)
            self.assertEqual(len(strict.rows), keep)
            for row in strict.rows:
                u,v = (b,a) if row.scale.reverse else (a,b)
                for D,t in zip((W,H),row.scale.ratios()):
                    x,y = rev.ratios(D,u,v)
                    self.assertLess(x,t)
                    self.assertLess(t,y)
            for n in range(1,W*H//(a*b)+3):
                self.assertEqual(strict.orientations(n),rev.orientations(*args,n))

    def test_extreme(self):
        b = 2**2027+3
        args = (b*b,b*b+b,b,b)
        system = polygon(*args)
        n = b*(b+1)
        self.assertEqual(system.orientations(n), (0,n))
        self.assertIsNone(system.orientations(n+1))
        self.assertTrue(system.allows(1,Q(7,3)))
        self.assertFalse(system.allows(-1,3))
        self.assertRaises(ValueError, system.orientations, True)
        self.assertRaises(ValueError, polygon, 2, 100, 2, 3)
        self.assertRaises(ValueError, polygon, *args, reversible=1)


if __name__ == "__main__":
    unittest.main()
