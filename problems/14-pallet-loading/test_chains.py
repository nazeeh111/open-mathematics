"""Regression tests for the paper's binary chain reader and constructors."""

import unittest
from itertools import product
from math import gcd
from random import Random

from audit_turns import check
from cyclic import Grid

from chain_barrier import capacity, example
from chain_records import Move, Node, Reader, verify
from chain_reduction import compact, pure
from chain_strips import _minimum, order, surround


class TestChains(unittest.TestCase):
    def test_signs(self):
        a, b = 2, 3
        root = Node(17, 14, (Move(2, -1), Move(-1, 1)))
        reader = Reader(53, 43, 9, 6, (root,))
        self.assertEqual((reader.count, reader.depth), (38, 1))
        self.assertTrue(verify(53, 43, 9, 6, 38, (root,), max_depth=1))
        self.assertFalse(verify(53, 43, 9, 6, 39, (root,)))
        tiles = [reader.tile_at(i) for i in range(reader.count)]
        check(53, 43, 9, 6, 38, tiles)
        for wrong in (-1, False, 38, 1.0):
            with self.assertRaises(IndexError):
                reader.tile_at(wrong)
        for move in (
            Move(0, 0),
            Move(3, 2),
            Move(2, 1, 0),
            Move(2, 1, child=0),
            Move(2, 1, child=-2),
            Move(2, 1, copies=True),
            Move(-7, 1),
            Move(2, -5),
            Move(2**600, 0),
            Move(0, 2, 2**800),
            None,
        ):
            self.assertFalse(verify(17, 14, a, b, 1, (Node(17, 14, (move,)),)))
        for wrong in (
            (),
            [],
            (root, root),
            (Node(0, 14, ()),),
            (Node(17, 14, [], False),),
        ):
            self.assertFalse(verify(16, 14, a, b, 1, wrong))

    def test_children(self):
        inner = Node(2, 16, (Move(1, 1), Move(0, 1)))
        outer = Node(7, 16, (Move(1, 0), Move(0, 8, child=0)), True)
        t = (inner, outer)
        self.assertTrue(verify(7, 16, 2, 5, 11, t))
        self.assertTrue(verify(7, 16, 2, 5, 11, t, max_depth=2))
        for limit in (1, 0, False, 2.0):
            self.assertFalse(verify(7, 16, 2, 5, 11, t, max_depth=limit))
        self.assertFalse(verify(7, 16, 2, 5, 12, t))
        r = Reader(7, 16, 2, 5, t)
        check(7, 16, 2, 5, 11, [r.tile_at(i) for i in range(11)])
        for bad in (Node(5, 2, ()), outer, Node(2, 15, (Move(1, 0),))):
            self.assertFalse(verify(7, 16, 2, 5, 1, (bad, outer)))
        # For normalized 1 by 1, a self-sized gap may not have a child.
        self.assertFalse(
            verify(1, 1, 1, 1, 1, (Node(1, 1, ()), Node(1, 1, (Move(1, -1, child=0),))))
        )

    def test_zero_and_pure(self):
        for a, b in ((1, 1), (1, 11), (13, 1)):
            self.assertEqual(
                Reader(b * 25, a * 22, a, b, (Node(b * 25, a * 22, (), a > b),)).count,
                550,
            )
        self.assertEqual(Reader(6, 6, 3, 5, (pure(3, 5, 2, 6),)).count, 0)
        # Zero contribution repeated. No division by zero on lookup.
        n = 1 << 700
        root = Node(n, n, (Move(0, 0, n),))
        r = Reader(n, n, 1, 1, (root,))
        self.assertEqual(r.tile_at(r.count - 1), Grid(n - 1, n - 1, 1, 1, 1, 1))
        self.assertEqual(compact(1, 1, root).moves, ())

    def test_exchange(self):
        root = Node(17, 26, (Move(4, 0), Move(0, 4)))
        self.assertEqual(Reader(17, 26, 3, 5, (root,)).count, 22)
        new = compact(3, 5, root)
        self.assertEqual(new.moves, (Move(3, 1), Move(1, 3)))
        self.assertEqual(Reader(17, 26, 3, 5, (new,)).count, 28)

    def test_binary_runs(self):
        M = 1 << 4096
        first = 3 + 6 * (1 << 1024)
        W, H = 4 * M + first, 8 + 3 * M
        root = Node(W, H, (Move(2, -1, M),))
        r = Reader(W, H, 2, 3, (root,))
        self.assertEqual(r.count, (W * H - 5 * M) // 6)
        start = first * 8 // 6 + (first + 1) * (H - 8) // 6 + 2
        length = (3 * 8 + 4 * (H - 5)) // 6
        self.assertEqual(r.tile_at(0), Grid(0, 0, 3, 2, 1, 1))
        self.assertEqual(r.tile_at(start - 1), Grid(first + 2, 0, 2, 3, 1, 1))
        for j in (1, 2, M // 2, M - 1):
            idx = start + (j - 1) * length
            self.assertEqual(r.tile_at(idx), Grid(first + 4 * j - 3, 3 * j, 3, 2, 1, 1))
            self.assertEqual(
                r.tile_at(idx + length - 1), Grid(first + 4 * j + 2, 3 * j, 2, 3, 1, 1)
            )
        self.assertEqual(r.tile_at(r.count - 1), Grid(W - 3, H - 2, 3, 2, 1, 1))

    def test_huge_child_and_proper_depth(self):
        # Every step is a full-height gap. Each split uses two copies.
        # Construct with widths divisible by both sides from the first cut.
        rows = [Node(6, 6, ())]
        for j in range(1, 1100):
            rows.append(Node(6 << j, 6, (Move(3 << (j - 1), -2, 2, j - 1),)))
        prog = tuple(rows)
        r = Reader(rows[-1].width, 6, 2, 3, prog)
        self.assertEqual((r.depth, r.count), (1100, 6 << 1099))
        self.assertEqual(
            r.tile_at(r.count - 1), Grid(rows[-1].width - 3, 4, 3, 2, 1, 1)
        )

    def test_barrier(self):
        self.assertEqual(capacity(2, 2), 53)
        self.assertEqual(capacity(2, 2, restricted=True), 52)
        for d, J in ((2, 1), (2, 2), (1 << 127, 1 << 513)):
            b = 3 * d + 1
            for r in (2, 5, b - 2):
                H = 3 * b + r
                check(3 * J * b + 1, H, 3, b, capacity(d, J, r), example(d, J, r))

    def test_minimum(self):
        rng = Random(55)
        for _ in range(5000):
            n, a, b, d, p, q = (
                rng.randint(lo, hi)
                for lo, hi in (
                    (0, 25),
                    (0, 80),
                    (1, 50),
                    (-100, 100),
                    (-30, 30),
                    (-14, 14),
                )
            )

            def score(t, a=a, b=b, d=d, p=p, q=q):
                return p * t + q * ((a * t + d) // b)

            self.assertEqual(_minimum(n, a, b, d, p, q), min(range(n + 1), key=score))

    def test_strips(self):
        for a, b in ((2, 3), (3, 5), (7, 5), (5, 13), (1, 8)):
            for i, j in product(range(b), repeat=2):
                x, y = a * b, a * b
                seed = (Node(x, y, (), a > b),)
                W, H = x + a * i, y + a * j
                program = surround(a, b, W, H, seed)
                r = Reader(W, H, a, b, program)
                dp = [[0] * (j + 1) for _ in range(i + 1)]
                for u, v in product(range(i + 1), range(j + 1)):
                    dp[u][v] = max(
                        dp[u - 1][v] + (b + v) * a // b if u else 0,
                        dp[u][v - 1] + (b + u) * a // b if v else 0,
                    )
                self.assertEqual(r.count, a * b + dp[i][j])
                if (i + 3 * j) % 9 == 0:
                    check(W, H, a, b, r.count, [r.tile_at(k) for k in range(r.count)])
        self.assertEqual(order(5, 13, 12, 11, 1, 0), ((0, 4), (1, 11), (0, 7)))

    def test_binary_strips(self):
        # Fibonacci inputs also exercise the nonrecursive Euclidean solver.
        a = b = 1
        for _ in range(215):
            a, b = b, a + b
        self.assertEqual(gcd(a, b), 1)
        n = a * b
        t = surround(a, b, n + (b - 1) * a, n + (b - 2) * a, (Node(n, n, ()),))
        r = Reader(t[-1].width, t[-1].height, a, b, t)
        self.assertLess(len(t), 12 * b.bit_length())
        self.assertGreaterEqual(r.count, n)
        self.assertIn(r.tile_at(r.count - 1).w, (a, b))


if __name__ == "__main__":
    unittest.main()
