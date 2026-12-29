"""Independent tests for the two-corner construction and arithmetic reader."""
from fractions import Fraction
from random import Random
import unittest
from unittest.mock import patch

from audit_corner_obstruction import (
    check_block, instance, obstruction_block, verify_obstruction,
)
from corner_check import Node, Step, read_corners, verify_corners
from corner_lift import corner_cases, corner_certificate, try_corners


def wall(a, b, x, y, periods):
    """A CRT solution with the specified period count, using one solution mod ab."""
    z = x + ((y - x) * pow(a, -1, b) % b) * a
    if z < (z * pow(a, -1, b) % b) * a:
        z += a * b
    return z + a * b * periods


def board(a, b, g, h, U, V, p, q, signs=(1, 1)):
    x, y = signs
    return (wall(a, b, x*g*U, y*g*V, p), wall(a, b, x*h*V, y*h*U, q), a, b)


def fib(k):
    x, y = 0, 1
    for _ in range(k):
        x, y = y, x + y
    return x


def exponential(k):
    V = 1 << (2*k)
    a = V**3 + 1
    r = 1 << (k + 9)
    return board(a, a+2, 1, 1, 1, V, r, r)


def nongreedy(k):
    assert k%6 == 0
    U = fib(k) * fib(k+1)
    a = U**3 + 1
    r = fib(k//2)
    return board(a, a+2, 1, 1, U, U+1, r, r), (fib(k-1)*fib(k+1),)


def independent_tiles(test, args, packed, *, vacancies=None):
    """Sweep indexed tiles, optionally listing a prescribed small vacancy set."""
    W, H, a, b = args
    test.assertLessEqual(packed.count, 25000)
    edges = {0: [], W: []}
    for i in range(packed.count):
        x, y, w, h = packed.tile(i)
        test.assertIn((w, h), ((a, b), (b, a)))
        test.assertTrue(0 <= x < x+w <= W and 0 <= y < y+h <= H)
        edges.setdefault(x, []).append((1, y, y+h))
        edges.setdefault(x+w, []).append((-1, y, y+h))
    active, empty = set(), []
    cuts = sorted(edges)
    for j, x in enumerate(cuts):
        for sign, lo, hi in sorted(edges[x]):
            if sign == -1:
                active.remove((lo, hi))
            else:
                test.assertNotIn((lo, hi), active)
                active.add((lo, hi))
        last = 0
        for lo, hi in sorted(active) + [(H, H)]:
            test.assertGreaterEqual(lo, last)
            if vacancies is not None and last < lo and x < W:
                span = cuts[j+1] - x
                test.assertLessEqual(len(empty) + span * (lo-last), vacancies)
                empty.extend((u, v) for u in range(x, x+span) for v in range(last, lo))
            last = hi
    test.assertFalse(active)
    if vacancies is not None:
        test.assertEqual(len(empty), vacancies)
        return empty


class TestCorners(unittest.TestCase):
    def test_explicit(self):
        args = 430, 261, 8, 7
        case, = corner_cases(*args)
        cert = corner_certificate(case)
        packed = read_corners(*args, cert)
        self.assertEqual((len(cert), packed.count, packed.waste), (5, 2004, 6))
        independent_tiles(self, args, packed)
        self.assertTrue(verify_corners(*args, 2004, cert))
        self.assertTrue(verify_corners(*args, 2003, cert))
        self.assertFalse(verify_corners(*args, 2005, cert))
        scaled = 2154, 1306, 35, 40
        packed2 = read_corners(*scaled, cert)
        independent_tiles(self, scaled, packed2)
        for i in (0, 1, 1753, 2003):
            self.assertEqual(tuple(5*v for v in packed.tile(i)), packed2.tile(i))
        for i in (-1, 2004, False, 1.5):
            with self.assertRaises(IndexError):
                packed.tile(i)

    def test_two_parts(self):
        args = 46488045, 24059154, 976, 1113
        case, = corner_cases(*args)
        self.assertEqual(case.partition_cost((21,)), Fraction(47, 1113))
        self.assertEqual(case.partition_cost((2, 19)), Fraction(115167, 3439912))
        self.assertLess(case.partition_cost((2, 19)), case.partition_cost((21,)))
        cert = corner_certificate(case, parts=(2,19))
        self.assertTrue(verify_corners(*args, 1029619248, cert))
        self.assertFalse(verify_corners(*args, 1029619249, cert))
        for parts in ((0,21), (10,10), (2,3,16), [2,19]):
            with self.assertRaises(ValueError):
                corner_certificate(case, parts=parts)

    def test_five_line_example(self):
        args = 430, 261, 8, 7
        # Repeat the unit-square subproblem by using a single run.
        cert = (
            Node(30, 30, 8, (Step(2, 2),)),
            Node(114, 114, 8, (Step(9, -2, 1, 0),)),
            Node(97, 97, 8, (Step(6, 7),)),
            Node(218, 121, 7, (Step(15, -6, 2, 2),)),
            Node(430, 261, 8, (Step(16, -14, 1, 1), Step(29, -15, 1, 3))),
        )
        self.assertTrue(verify_corners(*args, 2004, cert))
        self.assertFalse(verify_corners(*args, 2005, cert))
        generated = read_corners(*args, corner_certificate(corner_cases(*args)[0]))
        packed = read_corners(*args, cert)
        vacant = {(x, y) for x in range(430) for y in range(261)}
        for i in range(packed.count):
            self.assertEqual(packed.tile(i), generated.tile(i))
            x, y, w, h = packed.tile(i)
            for u in range(x, x+w):
                for v in range(y, y+h):
                    vacant.remove((u, v))
        self.assertEqual(vacant, {(126, 70), (126, 71), (127, 70), (127, 71),
                                  (254, 77), (359, 85)})
        self.assertEqual({(x % 8, y % 8) for x, y in vacant},
                         {(x, y) for x in (6, 7) for y in (5, 6, 7)})
        self.assertEqual({(x % 7, y % 7) for x, y in vacant},
                         {(x, y) for x in (0, 1, 2) for y in (0, 1)})

    def test_gap_illustrations(self):
        for W, alpha, beta, corner, side in ((13, 2, 1, 5, 3), (14, 1, 2, 4, 6)):
            args = W, W, 4, 5
            packed = read_corners(*args, (Node(W, W, 4, (Step(alpha, beta),)),))
            self.assertEqual((packed.count, packed.waste), (8, side**2))
            independent_tiles(self, args, packed)
            for i in range(8):
                x, y, w, h = packed.tile(i)
                self.assertTrue(x+w <= corner or y+h <= corner or
                                x >= corner+side or y >= corner+side)

    def test_sharing_illustration(self):
        args = 58523, 58374, 29, 31
        case, = corner_cases(*args)
        self.assertEqual((case.U, case.V, case.p, case.q), (1, 26, 64, 64))
        self.assertEqual(case.weight(1), Fraction(15, 31))
        cert = corner_certificate(case)
        self.assertTrue(verify_corners(*args, 3800024, cert))
        self.assertFalse(verify_corners(*args, 3800025, cert))
        # Each empty step gives one unit square. Count copies from the
        # records, skipping the sign changes and the final attachment.
        weights = []
        for node in cert:
            weights.append(sum(s.copies * (1 if s.child < 0 else weights[s.child])
                               for s in node.steps))
        self.assertEqual(weights[-1], 26)

        def skip_changes(i):
            while len(cert[i].steps) == 1 and cert[i].steps[0].child >= 0:
                i = cert[i].steps[0].child
            return i

        levels, distinct = [], []
        layer = [weights.index(25)]
        while layer:
            levels.append([weights[i] for i in layer])
            distinct.append(len(set(layer)))
            layer = [skip_changes(s.child) for i in layer for s in cert[i].steps
                     if s.child >= 0]
        self.assertEqual(levels, [[25], [12, 13], [6, 6, 6, 7],
                                  [2, 4, 2, 4, 2, 4, 4, 3], [2]*9 + [1]])
        self.assertEqual(distinct, [1, 2, 2, 3, 2])

    def test_two_strips_needed_for_initial_squares(self):
        s = 1 << 22
        V = s**4
        b = 4*s*s*V + 1
        a = b + 4*s*s
        args = board(a, b, 4*s-1, 4*s-3, 2*s+1, V, 512*s, 512*s)
        case, = corner_cases(*args)
        self.assertGreater(case.weight(case.U), Fraction(1, 2))
        self.assertLess(case.weight(s), Fraction(1, s))
        self.assertLess(case.weight(s+1), Fraction(1, s))
        self.assertGreater((V // case.U - 1) * case.weight(case.U),
                           (case.p + 1) * (case.q + 1))
        self.assertFalse(case.sufficient((case.U,)))
        self.assertIsNone(corner_certificate(case))
        parts = s, s+1
        self.assertTrue(case.sufficient(parts))
        cert = corner_certificate(case, parts=parts)
        self.assertTrue(verify_corners(*args, case.count, cert))
        self.assertFalse(verify_corners(*args, case.count + 1, cert))

    def test_suboptimal_tree(self):
        # The expanded-tree lower bound requires the target loss.
        args = exponential(12)
        case, = corner_cases(*args)
        W, H, a, b = args
        R = (W - b * (W * pow(b, -1, a) % a)) // a
        T = (H - a * (H * pow(a, -1, b) % b)) // b
        cert = (Node(W, H, a, (Step(R, T % a),)),)
        packed = read_corners(*args, cert)
        self.assertGreater(case.V, 3 * (case.p+1))
        self.assertGreater(packed.count, 0)
        self.assertLess(packed.count, case.count)
        self.assertFalse(verify_corners(*args, case.count, cert))

    def test_unexpressible_empty_root(self):
        self.assertEqual(corner_cases(1, 1, 5, 7), ())
        self.assertFalse(verify_corners(1, 1, 5, 7, 1, (Node(1, 1, 5, ()),)))

    def test_generic_runs(self):
        # A mixed-order node with both signs, two maximal charges, and
        # repeated references to one complete grid in each direction.
        child = Node(15, 15, 3, ())
        root = Node(180, 180, 3, (
            Step(5, -3, 6, 0), Step(-5, 3, 6, 0)))
        args = 180, 180, 3, 5
        packed = read_corners(*args, (child, root))
        self.assertEqual(packed.count, 2160)
        independent_tiles(self, args, packed)
        # Same x and y extents but one kind of gap left vacant.
        root2 = root._replace(steps=(Step(5, -3, 6), Step(-5, 3, 6, 0)))
        packed = read_corners(*args, (child, root2))
        self.assertEqual(packed.count, 2070)
        independent_tiles(self, args, packed)

    def test_mixed_zero_area(self):
        # Full wall of width ab, split into two tiled strips by a degenerate gap.
        args = 15, 13, 3, 5
        cert = (Node(15, 13, 3, (Step(0, 2),)),)
        packed = read_corners(*args, cert)
        self.assertEqual(packed.count, 13)
        independent_tiles(self, args, packed)

    def test_corruption(self):
        args = 430, 261, 8, 7
        case, = corner_cases(*args)
        cert = corner_certificate(case)
        root = cert[-1]
        z = root.steps[0]
        def replace(step):
            return cert[:-1] + (root._replace(steps=(step,)+root.steps[1:]),)
        bad = (
            (), list(cert), cert + cert, cert[::-1],
            cert[:-1] + (root._replace(width=431),),
            cert[:-1] + (root._replace(tile_width=9),),
            cert[:-1] + (root._replace(steps=()),),
            cert[:-1] + (root._replace(steps=(True,)),),
            (tuple.__new__(Node, ()),),
            replace(tuple.__new__(Step, ())),
            replace(z._replace(alpha=z.alpha+1)),
            replace(z._replace(beta=z.beta-1)),
            replace(z._replace(alpha=True)),
            replace(z._replace(copies=0)),
            replace(z._replace(copies=1 << 5000)),
            replace(z._replace(child=len(cert)-1)),
            replace(z._replace(child=-2)),
            replace(z._replace(child=-1)),
            replace(z._replace(child=True)),
            (Node(7, 8, 7, ()),) + cert,
        )
        for candidate in bad:
            self.assertFalse(verify_corners(*args, 2004, candidate))
        for n in (-1,0,True,2004.0):
            self.assertFalse(verify_corners(*args, n, cert))
        for other in ((0,261,8,7), (430,261,7,7), (430,261,1,7),
                      (430,261,8,9), (430,262,8,7)):
            self.assertFalse(verify_corners(*other, 2004, cert))

    def test_tie(self):
        # Simultaneous equality with two compatible choices modulo 5.
        cases = corner_cases(24,41,5,7)
        self.assertEqual(len(cases), 2)
        self.assertTrue(all(c.waste == 4 for c in cases))

    def test_unequal_scales_and_all_signs(self):
        # The physical terminal rectangles have aspect ratio 1:2.
        for sa in (-1, 1):
            for sb in (-1, 1):
                for p, q in ((7, 8), (10, 7)):
                    args = board(11, 13, 1, 2, 2, 3, p, q, (sa, sb))
                    case, = corner_cases(*args)
                    reversed_case, = corner_cases(*args[:2], 13, 11)
                    self.assertEqual(case, reversed_case)
                    self.assertEqual((case.g, case.h, case.signs), (1, 2, (sa, sb)))
                    cert = corner_certificate(case)
                    packed = read_corners(*args, cert)
                    empty = independent_tiles(self, args, packed, vacancies=12)
                    for z, sign, width, height in ((11, sa, 2, 6), (13, sb, 3, 4)):
                        x, y = (0, 0) if sign > 0 else (z-width, z-height)
                        expected = {(x+i, y+j) for i in range(width) for j in range(height)}
                        self.assertEqual({(u % z, v % z) for u, v in empty}, expected)

    def test_obstruction(self):
        # In this family the second corner is not tight.
        self.assertEqual(corner_cases(265727, 11837, 45, 91), ())
        args = instance(7, 64, 2)
        self.assertTrue(verify_obstruction(*args, 768110, 7))
        self.assertFalse(verify_obstruction(*args, 768111, 7))
        self.assertFalse(verify_obstruction(*args, 1, 9))
        self.assertFalse(verify_obstruction(*args, True, 7))
        self.assertFalse(verify_obstruction(*instance(7, 63, 2), 1, 7))
        self.assertFalse(verify_obstruction(*instance(7, 64, 1), 1, 7))
        group, gaps = obstruction_block(7, 64, 2, 4)
        self.assertEqual(gaps, ((126947, 6825, 1, 7),))
        check_block(7, *args[:2], 4, group, gaps)
        with self.assertRaises(AssertionError):
            check_block(7, *args[:2], 4, group, ((126947, 6826, 1, 7),))

    def test_tall_obstruction(self):
        # This script keeps the theorem axes even when the height is longer.
        m = 7
        W, H, a, b = instance(m, 64, 2**180)
        n = W*H // (a*b)
        self.assertTrue(verify_obstruction(W, H, a, b, n, m))
        for j in range(m+3):
            check_block(m, W, H, j, *obstruction_block(m, 64, 2**180, j))

    def test_minimizing_partitions(self):
        # Independent dynamic program with no two-part limit, on unequal scales.
        for U in range(1, 28):
            V = U + 2
            args = board(197, 211, 2, 3, U, V, 120000, 100000)
            case, = corner_cases(*args)
            dp = [Fraction(0)]
            for n in range(1, U+1):
                dp.append(min(dp[n-t] + case.weight(t)/t for t in range(1, n+1)))
            parts = [(U,)] + [(t, U-t) for t in range(1, U//2+1)]
            best = min(parts, key=case.partition_cost)
            self.assertEqual(dp[-1], case.partition_cost(best))
            self.assertTrue(case.sufficient(best))
            self.assertTrue(verify_corners(*args, case.count,
                                          corner_certificate(case, parts=best)))

    def test_repeated_and_unbalanced(self):
        # a=b+1 has a unit phase of low cost. The first run is enormous.
        V = 1 << 2500
        b = V**2 + 1
        a = b + 1
        args = board(a, b, 1, 1, 1, V, 4, 4)
        case, = corner_cases(*args)
        cert = corner_certificate(case)
        self.assertIsNotNone(cert)
        self.assertEqual(max(t.copies for n in cert for t in n.steps), V-1)
        self.assertLessEqual(len(cert), 6)
        packed = read_corners(*args, cert)
        self.assertEqual((packed.count, packed.waste), (case.count, V))
        for i in (0, packed.count//2, packed.count-1):
            x,y,w,h = packed.tile(i)
            self.assertTrue(0<=x<x+w<=args[0] and 0<=y<y+h<=args[1])
        for p,q in ((1 << 80, 300000), (300000, 1 << 80)):
            v = 1 << 72
            a = v**3 + 1
            args = board(a, a+2, 1, 1, 1, v, p, q)
            case, = corner_cases(*args)
            self.assertTrue(case.sufficient((1,)))
            self.assertTrue(verify_corners(*args, case.count, corner_certificate(case)))

    def test_repeated_subtrees(self):
        for k in (6, 15, 40, 80):
            args = exponential(k)
            case, = corner_cases(*args)
            self.assertTrue(case.sufficient((case.U,)))
            cert = corner_certificate(case)
            self.assertLess(len(cert), 10*k+10)
            packed = read_corners(*args, cert)
            self.assertEqual(packed.waste, 1 << (2*k))
            self.assertEqual(packed.count, case.count)
            self.assertTrue(verify_corners(*args, case.count, cert))
            self.assertFalse(verify_corners(*args, case.count + 1, cert))

    def test_fibonacci(self):
        for k in (60, 90, 120):
            args, cuts = nongreedy(k)
            case, = corner_cases(*args)
            self.assertTrue(case.sufficient((case.U,)))
            self.assertLess((case.p+1)*(case.q+1), case.U * case.weight(1))
            self.assertIsNone(corner_certificate(case))
            cert = corner_certificate(case, cuts=cuts)
            self.assertTrue(verify_corners(*args, case.count, cert))
            self.assertTrue(verify_corners(*args, case.count,
                            try_corners(case, attempts=20, rng=Random(923))))

    def test_independent_reader(self):
        args = exponential(10)
        case, = corner_cases(*args)
        cert = corner_certificate(case)
        with patch('corner_lift._Tree._record', side_effect=AssertionError), \
             patch('corner_lift.Corner.weight', side_effect=AssertionError):
            self.assertTrue(verify_corners(*args, case.count, cert))


if __name__ == '__main__':
    unittest.main()
