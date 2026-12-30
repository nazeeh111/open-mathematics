"""Regression tests for saturated lines and the nine-variable formulation."""
import unittest
from random import Random
from unittest.mock import patch

import audit_saturated_lines as audit
import saturated_lines as sl
from sample_lattice import lattice_point


class SaturatedLines(unittest.TestCase):
    def test_late_rejection_in_oracle(self):
        # Synthetic monotone responses. The first marking forces 1, 2, 3,
        # then rejects in round four. The second marking is unrestricted.
        def later(W, H, u, v, K, J, f, g):
            return f > g if (W, u) in {(6, 2), (9, 3)} else True

        with patch.object(audit, "test", side_effect=later):
            self.assertEqual(audit.survivors(6, 9, 2, 3, 10, 5), 2)

    def test_two_rounds(self):
        dims = 37, 30, 3, 8
        n = 46
        good = [k for k in range(n+1) if sl.fits(*dims, n, k, 1)]
        self.assertEqual(good, [18])
        self.assertEqual(sl.split(*dims, n, cutoff=0), 18)
        self.assertIsNone(sl.split(*dims, n))
        self.assertTrue(sl.partition_fits(*dims, 45, 24))
        self.assertEqual(sl._forced(37, 30, 3, 8, 18, 28, 0), 9)
        self.assertFalse(sl._test(30, 37, 8, 3, 18, 28, 3, 9))
        for f in range(13):
            want = min(36+f, 45) if f >= 4 else -1
            self.assertEqual(sl._capacity(30, 3, 8, 12, 28, f, 0), want)

    def test_domains(self):
        self.assertEqual(sl.split(7, 12, 3, 9, 2), 0)
        self.assertIsNone(sl.split(7, 12, 3, 9, 3))
        self.assertTrue(sl.fits(13, 9, 4, 4, 6, 4))
        self.assertFalse(sl.partition_fits(13, 9, 4, 4, 7, 4))
        self.assertIsNone(sl.split(1, 1, 2, 5, 1))
        self.assertEqual(sl._capacity(17, 4, 5, 2, 6, 2, 3), 0)
        self.assertEqual(sl._capacity(17, 4, 5, 2, 6, 1, 3), -1)
        for bad in (True, -1, None, 2.0, "3"):
            with self.assertRaises(ValueError):
                sl.fits(37, 30, 3, 8, 46, bad)
            with self.assertRaises(ValueError):
                sl.split(37, 30, 3, 8, 46, cutoff=bad)
            with self.assertRaises(ValueError):
                sl.fits(37, 30, 3, 8, 46, 18, rounds=bad)
        with self.assertRaises(ValueError):
            sl.fits(37, 30, 3, 8, 46, 18, 0)
        with self.assertRaises(ValueError):
            sl.fits(37, 30, 3, 8, 46, 47)
        with self.assertRaises(ValueError):
            sl.split(37, 30, 3, 8, 0)

    def test_family(self):
        for m in range(2, 8):
            n = 124*m+27
            args = 55*m+12, 124, 5, 11, n
            expected = [25*m+5+55*j for j in range(1, m+1)]
            self.assertEqual([k for k in range(n+1) if sl.fits(*args, k, 1)],
                             expected)
            for k in expected:
                self.assertTrue(sl.partition_fits(*args, k))
                for W, H, u, v, rev in sl._axes(*args[:4]):
                    K, J = (n-k, k) if rev else (k, n-k)
                    self.assertTrue(sl._test(W, H, u, v, K, J, 0, 0))
        m = (1 << 1100)+7
        W, H, n = 55*m+12, 124, 124*m+27
        k = 25*m+60
        self.assertTrue(sl.partition_fits(W, H, 5, 11, n, k))
        self.assertFalse(sl.fits(W, H, 5, 11, n, k+1))
        self.assertTrue(sl.fits(H, W, 11, 5, n, n-k))
        self.assertTrue(sl.fits(W*3+1, H*3+2, 33, 15, n, k))

    def test_profiles(self):
        # Every row type used for the surviving family, checked separately.
        for m in range(2, 7):
            W, H = 55*m+12, 124
            cases = [
                (W, H, 5, 11, 4, 9, 3, 8, 1, 0, 25, 2, 5*m-3),
                (W, H, 11, 5, 5, 16, 0, 22, 3, 1, 11, 9, 11*m-2),
                (H, W, 11, 5, 9, 11*m-2, 0, 11*m, 1, 1, 5*m+1, 5, 16),
                (H, W, 5, 11, 2, 5*m-3, 4, 5*m-1, 3, 0, 11*m+3, 4, 9)]
            for x, y, u, v, d, D, e, E, waste, high, delta, low, top in cases:
                self.assertEqual([i for i in range(x//v+1) if (x-i*v) % u == 0],
                                 list(range(low, top+1, u)))
                for first, last, rest in ((d, D, 0), (e, E, waste)):
                    self.assertLess(last, y//v)
                    for i in range(first, last+1, u):
                        self.assertEqual((y-i*v) % u, rest)
                for j in range(1, m+1):
                    k, l = 25*m+5+55*j, 99*m+22-55*j
                    K, J = (k, l) if (x == W) == (u == 5) else (l, k)
                    self.assertTrue(low*delta <= K <= top*delta)
                    vals = []
                    for i in (0, 1):
                        p = x//u+i
                        r = int(i == high)
                        self.assertIn(J, range((p-r)*d+r*e, (p-r)*D+r*E+1, u))
                        vals.append((y*p-J*v-r*waste)//u)
                    self.assertEqual(vals[1]-vals[0], delta)
                    self.assertEqual(u*vals[0]+(x % u)*delta, K*v)

    def test_nine_variables(self):
        cases = [(37, 30, 3, 8, 46), (109, 109, 7, 12, 141),
                 (214, 116, 11, 17, 132), (122, 124, 5, 11, 275)]
        count = 0
        for W, H, a, b, n in cases:
            axes = sl._axes(W, H, a, b)
            box = tuple((0, w//u) for w, _, u, _, _ in axes)
            lo, hi = max(0, n-W//a*(H//b)), min(n, W//b*(H//a))
            expected = [k for k in range(lo, hi+1) if sl.fits(W, H, a, b, n, k, 1)]
            system = sl._system(axes, n, box, lo, hi)
            if system is None:
                self.assertFalse(expected)
                continue
            lo, hi, rows = system
            self.assertTrue(all(len(row) == 10 for row in rows))
            point = lattice_point(rows)
            count += 1
            if not expected:
                self.assertIsNone(point)
            else:
                self.assertIn(point[0], expected)
                self.assertTrue(all(sum(v*r for v, r in zip(point, row))
                                    <= row[-1] for row in rows))
        self.assertGreaterEqual(count, 2)

    def test_interval_restrictions(self):
        rng = Random(93725)
        # Real projection may remove an integer count only if a local
        # capacity test fails. The full rows recover the same answer.
        for _ in range(250):
            a, b = sorted(rng.sample(range(1, 12), 2))
            W, H = rng.randint(b, 9*b), rng.randint(b, 9*b)
            n = rng.randint(1, W*H//(a*b))
            axes = sl._axes(W, H, a, b)
            box = []
            for w, _, u, _, _ in axes:
                end = w//u
                box.append((rng.randint(0, end//2), rng.randint(end//2, end)))
            lo, hi = max(0, n-W//a*(H//b)), min(n, W//b*(H//a))
            if lo > hi:
                continue
            system = sl._system(axes, n, box, lo, hi)
            for k in {lo, hi, (lo+hi)//2}:
                heights, ok = [], True
                for j, (w, h, u, v, rev) in enumerate(axes):
                    K, J = (n-k, k) if rev else (k, n-k)
                    f, g = box[j][1], box[j ^ 1][0]
                    ok &= sl._test(w, h, u, v, K, J, f, g)
                    heights.extend((sl._capacity(h, u, v, w//u, J, f, g),
                                    sl._capacity(h, u, v, w//u+1, J, f, 0)))
                point = [k]+heights
                hit = system is not None and all(
                    sum(i*j for i, j in zip(point, row)) <= row[-1]
                    for row in system[2])
                self.assertEqual(ok, hit, (W, H, a, b, n, k, box))


if __name__ == "__main__":
    unittest.main()
