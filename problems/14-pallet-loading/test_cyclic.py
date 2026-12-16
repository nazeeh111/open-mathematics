"""Read the original five integers and replay small certificates against unit cells."""
from dataclasses import replace
from itertools import product
from math import gcd
import unittest

from cyclic import (Array, Grid, bar_bound, decide, fold_map, representations,
                    verify_array, verify_grids)


def can_place(W, H, a, b, n):
    """Independent first-free-cell search. It admits vacancies in arbitrary cells."""
    if W * H < a * b * n:
        return False
    mask = (1 << (W * H)) - 1
    base = [(w, h, sum(((1 << w) - 1) << (W * j) for j in range(h)))
            for w, h in {(a, b), (b, a)}]

    def go(free, need):
        if need == 0:
            return True
        if free.bit_count() < need * a * b:
            return False
        at = (free & -free).bit_length() - 1
        y, x = divmod(at, W)
        for w, h, tile in base:
            if x + w <= W and y + h <= H and free & (tile << at) == tile << at:
                if go(free ^ (tile << at), need - 1):
                    return True
        return go(free ^ (1 << at), need)

    return go(mask, n)


def replay(test, W, H, a, b, n, grids):
    cells = set()
    count = 0
    for g in grids:
        test.assertIn((g.w, g.h), ((a, b), (b, a)))
        for i, j in product(range(g.columns), range(g.rows)):
            x, y = g.x + i*g.w, g.y + j*g.h
            test.assertTrue(0 <= x < x+g.w <= W and 0 <= y < y+g.h <= H)
            covered = set(product(range(x, x+g.w), range(y, y+g.h)))
            test.assertTrue(cells.isdisjoint(covered))
            cells.update(covered)
            count += 1
    test.assertEqual(count, n)
    test.assertEqual(len(cells), n*a*b)
    return set(product(range(W), range(H))) - cells


def all_grids(z, a, b):
    return [z.grid_at(i, j, a, b)
            for i, j in product(range(z.R + z.T), repeat=2)]


class CyclicTests(unittest.TestCase):
    def test_agreement_on_all_small_promised_inputs(self):
        seen = set()
        for W, H in product(range(1, 13), repeat=2):
            for a, b in product(range(2, 8), repeat=2):
                if gcd(a, b) != 1:
                    continue
                def solutions(l):
                    return sum((l-a*i) % b == 0 for i in range(l//a+1))
                if max(solutions(W), solutions(H)) > 1:
                    continue
                for n in range(1, W*H//(a*b)+1):
                    k = W*H-n*a*b
                    if not (0 < k < min(a,b) or
                            0 < k == bar_bound(W,H,a) == bar_bound(W,H,b)):
                        continue
                    args = W,H,a,b,n
                    z = decide(*args)
                    self.assertEqual(z is not None, can_place(*args), args)
                    seen.add(bool(z))
                    if z is not None:
                        self.assertTrue(verify_array(*args, z))
                        replay(self, *args, all_grids(z, a, b))
        self.assertEqual(seen, {False, True})

    def test_simultaneous_bar_equality(self):
        for args, expected in [
            ((14,26,4,5,18), Array(1,2,5,4,10,8)),
            ((17,17,7,10,4), Array(1,1,10,7,10,7)),
            ((18,22,4,7,14), None),
        ]:
            W,H,a,b,n=args
            k = W*H-n*a*b
            self.assertGreaterEqual(k, min(a,b))
            self.assertEqual((bar_bound(W,H,a),bar_bound(W,H,b)),(k,k))
            self.assertEqual(decide(*args), expected)
            if expected:
                self.assertTrue(verify_array(*args, expected))
                replay(self, *args, all_grids(expected,a,b))
        with self.assertRaises(ValueError):
            decide(5,4,2,3,3)

    def test_general_arrays(self):
        for R, T in product(range(1, 7), repeat=2):
            for a, b, N, D, M, C in [(3,2,6,4,3,2), (4,3,8,3,12,6),
                                     (2,5,10,10,6,5), (7,4,14,12,7,4)]:
                z = Array(R, T, N, D, M, C)
                args = z.width, z.height, a, b, z.area_covered // (a*b)
                self.assertTrue(verify_array(*args, z))
                gs = all_grids(z, a, b)
                self.assertTrue(verify_grids(*args, gs))
                self.assertEqual(len(replay(self, *args, gs)), z.waste)

    def test_exponentially_many_required_gaps(self):
        for t in (5, 8, 16, 2**1024):
            k = t-2
            W, H = (k+1)*t+1, (k+1)*(t+1)-1
            n = (W*H-k)//(t*(t+1))
            args = W,H,t+1,t,n
            z = decide(*args)
            self.assertEqual(z, Array(k,1,t+1,t,t+1,t))
            self.assertTrue(verify_array(*args, z))
            self.assertFalse(verify_array(W,H,t,t+1,n+1,z))
            self.assertFalse(verify_array(*args, replace(z, C=t-1)))
            self.assertFalse(verify_array(W-1,H,t+1,t,n,z))
            self.assertFalse(verify_array(*args, replace(z, R=0)))
            self.assertFalse(verify_array(*args, replace(z, D=t*(t+1))))
            scale = 117
            scaled = W*scale+23,H*scale+1,(t+1)*scale,t*scale,n
            self.assertEqual(decide(*scaled), z)
            self.assertTrue(verify_array(*scaled, z))
            if t <= 16:
                holes = replay(self, *args, all_grids(z, t+1, t))
                self.assertEqual(len({x for x, y in holes}), k)
                self.assertEqual(len({y for x, y in holes}), k)

    def test_off_promise_shortening_counterexample(self):
        # The cyclic formula with R=2 and T=3 gives width 843. A shorter
        # board by one period still holds the target if width is nonunique.
        W, H, a, b, n = args = 531, 124, 13, 24, 211
        self.assertEqual(representations(H,a,b), 1)
        self.assertGreater(representations(W,a,b), 1)
        with self.assertRaises(ValueError):
            decide(*args)
        z = Array(2,3,169,168,26,24)
        self.assertEqual((z.width, z.height, z.waste), (W+a*b,H,12))
        self.assertFalse(verify_array(*args,z))
        gs = [Grid(0,0,a,b,2,2), Grid(0,48,b,a,1,4), Grid(0,100,a,b,15,1),
              Grid(24,52,a,b,2,2), Grid(26,0,b,a,1,4), Grid(50,0,a,b,37,2),
              Grid(50,48,b,a,13,2), Grid(50,74,b,a,6,2), Grid(194,74,a,b,13,1),
              Grid(195,98,b,a,14,2), Grid(362,48,a,b,13,1), Grid(363,72,b,a,7,2)]
        self.assertTrue(verify_grids(*args,gs))
        self.assertFalse(verify_grids(*args,gs + gs[:1]))
        self.assertFalse(verify_grids(*args,gs[:-1]))
        self.assertFalse(verify_grids(W-1,H,a,b,n,gs))
        self.assertFalse(verify_grids(W,H,a,b,n+1,gs))
        self.assertEqual(len(replay(self,*args,gs)),12)

    def test_fold(self):
        for a,b in product(range(1,12), repeat=2):
            if gcd(a,b) != 1:
                continue
            p = a*b
            keep = [1, 4, p+3, 3*p-1, 8*p+9]
            f = fold_map(a, b, keep)
            for x in [0]+keep:
                self.assertEqual(f(x), x)
            for x in range(5*p):
                self.assertEqual(f(x+p), f(x)+p)
                for w in (a,b):
                    self.assertGreaterEqual(f(x+w), f(x))
                    self.assertEqual((f(x+w)-f(x)) % w, 0)
        f = fold_map(3,5, [15])
        self.assertTrue(any(f(x)>f(x+1) for x in range(15)))

    def test_invalid(self):
        for bad in [0, -1, 1.0, True]:
            with self.assertRaises(ValueError):
                decide(5,5,2,3,bad)
        with self.assertRaises(ValueError):
            decide(12,12,3,4,12)
        with self.assertRaises(ValueError):
            fold_map(6,9,[])
        self.assertIsNone(decide(5,5,2,3,5))


if __name__ == '__main__':
    unittest.main()
