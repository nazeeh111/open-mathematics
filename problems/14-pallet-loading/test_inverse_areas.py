"""Independent arithmetic and end-to-end checks for matching vacancy areas."""
from dataclasses import replace
from fractions import Fraction
from math import isqrt
from random import Random
from unittest import TestCase, main

from inverse_areas import (C, PANEL, Layout, ThreeReader, check_dag, classify, decide,
                           forced_counts, inverse_data, make_dag, one_row_sufficient, prefix_bound,
                           rectangular_areas, three_areas, three_check, three_witness,
                           uniform, verify_three)


def lower_case(j):
    a, b = 2 * j * j, 2 * j**3 + 1
    p = a * b
    n = isqrt(j) // 4
    W = n * p + j**3 + b * ((j**2 - j**3) % a)
    H = n * p + 1 + b * ((j - 1) % a)
    return W, H, a, b, W * H // p


def upper_case(t, sign=-1):
    # For the positive sign the three-rectangle construction also applies.
    # For the negative sign the smaller table uses the low residues.
    a, b = t * t - 5, 2 * (t * t - 5) + 1
    p = a * b
    j = C * (isqrt(a.bit_length() + 2) + 1)
    W = j * p + t + b * ((sign - t) % a)
    H = j * p + t + b * ((5 * sign - t) % a)
    return W, H, a, b, W * H // p


class TestInverseAreas(TestCase):
    def test_full_sides_excluded_from_prefix_bounds(self):
        # A low-low rectangle may occupy every column class. The zero signed
        # residue must never be read as a positive side equal to the modulus.
        for a, W, H, n, false_bound in [(2, 2, 7, 2, 12), (2, 8, 7, 9, 10),
                                         (16, 4320, 4081, 4321, 61456)]:
            b, u = a*a - 1, a*(a - 1)
            p = a*b
            self.assertEqual(W*H - n*p, u)
            grids = []
            for i in range(1, a):
                x = (i - 1)*a
                grids.extend([(x, 0, a, b, 1, i), (x, i*b + 1, a, b, 1, a - i)])
            if W > u:
                grids.extend([(u, 0, b, a, a, a), (u, a*a, a, b, b, a - 1)])

            free = [(1 << W) - 1] * H
            for x, y, w, h, cols, rows in grids:
                self.assertEqual({w, h}, {a, b})
                self.assertTrue(0 <= x <= W - w*cols and 0 <= y <= H - h*rows)
                mask = ((1 << (w*cols)) - 1) << x
                for row in range(y, y + h*rows):
                    self.assertEqual(free[row] & mask, mask)
                    free[row] ^= mask
            self.assertEqual(sum(c*t for _, _, _, _, c, t in grids), n)
            holes = []
            for y, mask in enumerate(free):
                while mask:
                    bit = mask & -mask
                    holes.append((bit.bit_length() - 1, y))
                    mask ^= bit
            self.assertEqual(len(holes), u)
            self.assertEqual({(x % a, y % a) for x, y in holes},
                             {(i, j) for i in range(a) for j in range(1, a)})
            self.assertEqual({(x % b, y % b) for x, y in holes}, {(i, 0) for i in range(u)})

            # Using the absent class h = -a would give a false orientation bound.
            wrong_N = (W - u) // b - a*a
            self.assertEqual(H + a - 1 - (b - a)*wrong_N, false_bound)
            self.assertGreater(false_bound, n)
            if a == 16:
                lhs = Fraction(W*H, p*p) + Fraction(W + H, p) + 2
                self.assertLess(lhs, Fraction((a - 2)*(b - a), 2*b))
            for X, Y in ((W, H), (H, W)):
                self.assertIsNot(decide(X, Y, a, b, n), False)
                with self.assertRaises(ValueError):
                    prefix_bound(X, Y, a, b, -1, 1)
                with self.assertRaises(ValueError):
                    prefix_bound(X, Y, b, a, 1, -1)
                with self.assertRaises(ValueError):
                    forced_counts(X, Y, a, b, u)
                # Enlarge by full periods to isolate the residue test from the size test.
                self.assertFalse(one_row_sufficient(X + 100*PANEL*p, Y + 100*PANEL*p,
                                                    a, b, u))

        # Both signs at a tight positive minimum are still required.
        self.assertEqual(forced_counts(7, 7, 2, 3, 1), {(1, 1): (7, 7), (-1, 1): (4, 4)})
        self.assertIsNot(decide(7, 7, 2, 3, 8), False)
        self.assertEqual(forced_counts(14, 26, 4, 5, 4),
                         {(1, 1): (28, 10), (1, -1): (12, 6),
                          (-1, 1): (18, 10), (-1, -1): (22, 16)})
        self.assertIsNot(decide(14, 26, 4, 5, 18), False)

    def test_grid_roots(self):
        for r, t in [(0, 1), (1, 0), (0, 2**512), (2**256, 0)]:
            layout = Layout(r, t, 6, 5, 6, 5, 6, 5)
            dag = make_dag(layout)
            self.assertEqual(len(dag), 1)
            self.assertTrue(check_dag(*layout.size, 6, 5, 0, dag))
            self.assertEqual(dag[0].items[0].tag, -2 if not r else -3)
        for r, t in [(0, 0), (True, 0), (1, False), (-1, 2), (0, -1)]:
            with self.assertRaises(ValueError):
                make_dag(Layout(r, t, 6, 5, 6, 5, 6, 5))

    def test_four_answers(self):
        self.assertEqual(classify(7742, 7742, 45, 91, 14637),
                         (False, "descending vacancy columns"))
        self.assertIsNone(decide(7742, 7742, 45, 91, 14636))
        self.assertEqual(classify(11837, 11837, 45, 91, 34216),
                         (True, "three matched areas"))
        self.assertIs(decide(11837, 11837, 45, 91, 34217), False)
        self.assertIs(decide(27, 7, 31, 1, 1), False)
        with self.assertRaises(ValueError):
            decide(1, 2, 3, 4, False)

    def test_reader(self):
        args = 11837, 11837, 45, 91, 34216
        plan = three_witness(*args)
        self.assertTrue(three_check(*plan))
        self.assertTrue(verify_three(*args, plan))
        self.assertTrue(verify_three(3 * args[0] + 2, 3 * args[1], 273, 135, args[-1] - 1, plan))
        self.assertFalse(verify_three(*args[:4], args[-1] + 1, plan))
        self.assertFalse(verify_three(args[0] - 1, *args[1:], plan))
        self.assertFalse(verify_three(args[0], args[1], 45, 92, args[-1], plan))
        reader = ThreeReader(plan)
        self.assertEqual(reader.count, args[-1])
        row = [0] * reader.H
        # Mark every cell of each selected tile by row bit masks.
        # Only this modest example is expanded.
        for j in range(reader.count):
            x, y, w, h = reader.tile_at(j)
            self.assertIn((w, h), ((45, 91), (91, 45)))
            self.assertTrue(0 <= x <= reader.W - w and 0 <= y <= reader.H - h)
            mask = ((1 << w) - 1) << x
            for t in range(y, y + h):
                if row[t] & mask:
                    self.fail("overlapping tiles")
                row[t] |= mask
        self.assertEqual(sum(reader.W - z.bit_count() for z in row), 49)
        for j in (-1, reader.count, True):
            with self.assertRaises(IndexError):
                reader.tile_at(j)
        for broken in ((None,), plan[:-1] + ((None,) * 3,),
                       plan[:5] + ((None,) * 3, plan[6])):
            self.assertFalse(verify_three(*args, broken))
            with self.assertRaises(ValueError):
                ThreeReader(broken)

    def test_parameters(self):
        rng = Random(678)
        for i in range(256):
            r, s, d = [rng.randint(1, 40) for _ in range(3)]
            if i % 9 == 0:
                r = 1
            if i % 11 == 0:
                s = 1
            u, v = r + rng.randint(1, 50), s + rng.randint(1, 50)
            J, L = rng.choice((2, 3, 4, 511)), rng.choice((2, 3, 13))
            plan = rectangular_areas(r, s, u, v, d, J, L)
            self.assertTrue(three_check(*plan))
            a, b, W, H, n, outer, children = plan
            self.assertEqual(three_witness(W, H, a, b, n), plan)
            self.assertTrue(decide(7 * H + 3, 7 * W, 7 * b, 7 * a, n))
            self.assertFalse(decide(H, W, a, b, n + 1))
            self.assertFalse(three_check(a, b, W, H, n,
                                         (replace(outer[0], x=1),) + outer[1:], children))
            self.assertFalse(three_check(a, b, W, H, n, outer, children[:-1]))
            x, y, z = children[0]
            self.assertFalse(three_check(a, b, W, H, n, outer,
                                         ((x + 1, y, z),) + children[1:]))

    def test_tiny_and_large(self):
        for r, s, u, v, d in [(1, 1, 2, 2, 1), (1, 2, 12, 23, 5),
                               (2, 3, 17, 28, 1), (4, 9, 100, 195, 2),
                               (8, 1, 301, 41, 17), (2, 2, 7, 7, 2)]:
            a, b, W, H, _, _, _ = rectangular_areas(r, s, u, v, d)
            p = a * b
            for i, j in ((2, 2), (2, 99), (99, 2), (0, 0), (1, 0), (0, 1), (1, 1)):
                X, Y = W + (i - 2) * p, H + (j - 2) * p
                answer = decide(X, Y, a, b, X * Y // p)
                if min(i, j) >= 2:
                    self.assertIs(answer, True)
                elif min(u, v) >= 7 and u > r * (s + 1) and v > s * (r + 1):
                    self.assertIs(answer, False)
        m = 2**500 + 1
        a, b, W, H, n, grids, children = three_areas(m, 2**110, 2**270)
        self.assertTrue(three_check(a, b, W, H, n, grids, children))
        rd = ThreeReader(three_witness(W, H, a, b, n))
        prefix = sum(r.w * r.h // (a * b) for r in grids)
        for i in (0, 1, prefix - 1, prefix, prefix + (n - prefix) // 3, n - 1):
            x, y, w, h = rd.tile_at(i)
            self.assertTrue(0 <= x <= W - w and 0 <= y <= H - h)
            self.assertEqual({a, b}, {w, h})

    def test_inverse_scale(self):
        for j in (64, 65, 70, 2**80, 2**400):
            W, H, a, b, n = lower_case(j)
            self.assertEqual(inverse_data(a, b)[2], j)
            self.assertGreater(prefix_bound(W, H, a, b, 1, 1), n)
            self.assertIs(decide(H, W, b, a, n), False)
            counts = forced_counts(W, H, b, a, W * H - n * a * b)
            self.assertEqual(len(counts), 1)
            self.assertTrue(all(x + y > n for x, y in counts.values()))
            overlap = upper_case(j, 1)
            self.assertTrue(uniform(*overlap[:4]))
            self.assertEqual(classify(*overlap), (True, "three matched areas"))
            W, H, a, b, n = upper_case(j)
            self.assertIsNone(three_witness(W, H, a, b, n))
            self.assertTrue(uniform(W, H, a, b))
            self.assertEqual(W * H - n * a * b, j * j)
            self.assertEqual(classify(W, H, a, b, n), (True, "matching vacancy areas"))
            self.assertIs(decide(W, H, a, b, n + 1), False)

    def test_one_row_surplus(self):
        T = 20 * PANEL
        for W, H in ((2*T + 1, T + 1), (T + 1, 2*T + 1)):
            n = (W*H - 1) // 20
            for count in (1, n - 1, n):
                self.assertEqual(classify(W, H, 4, 5, count),
                                 (True, "one row of vacant residues"))
                self.assertIs(decide(7*W + 6, 7*H + 1, 35, 28, count), True)
            self.assertIs(decide(W, H, 4, 5, n + 1), False)

    def test_rate(self):
        T = 15 * PANEL
        U, V = 7 * T // 2 + 8, T + 4
        # The opposite dissection order now certifies this example too.
        # Check the one-row estimate directly, independent of dispatch order.
        self.assertTrue(one_row_sufficient(U, V, 3, 5, 2))
        self.assertIs(decide(U, V, 3, 5, (U * V - 2) // 15), True)
        self.assertIs(decide(V, U, 5, 3, (U * V - 2) // 15), True)
        j = 2**63
        W, H, a, b, n = lower_case(j)
        k = W * H - n * a * b
        self.assertFalse(one_row_sufficient(W, H, a, b, k))
        X = W + 10 * j * PANEL * a * b
        Y = H + PANEL * a * b
        self.assertTrue(one_row_sufficient(X, Y, a, b, k))
        self.assertTrue(decide(X, Y, a, b, X * Y // (a * b)))


if __name__ == "__main__":
    main(verbosity=2)
