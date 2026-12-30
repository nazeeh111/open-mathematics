"""Unit checks for the arithmetic reader, the mediants and the five inputs."""

import unittest
from dataclasses import replace
from math import gcd
from unittest.mock import patch

from track_bounds import admissible, decide, sharp, verify

from audit_stretch_large import family
from track_stretch import Neighbor, Stretched, coefficients, pieces, split, tile


class TestStretch(unittest.TestCase):
    def test_neighbors(self):
        count = 0
        for s in range(2, 88):
            for h in range(1, s):
                for k in (3, 4, 6):
                    b, c = admissible(k, s, h)
                    for r in (1, s // 2, s - 1, s, s + 1, 4 * s + 3, 2 * h + 5):
                        v = (r * c + b - 1) // b
                        blocks = list(split(s, h, r, v))
                        assert 1 <= len(blocks) <= 2
                        assert sum(z * d for z, d, g in blocks) == r
                        assert sum(z * g for z, d, g in blocks) == v
                        for z, d, g in blocks:
                            assert z > 0 and d <= b and 0 < g <= d and gcd(d, g) == 1
                            if d > 1:
                                assert sharp(k, d, g)
                                m, delta, C, D = coefficients(d, g, s, h)
                                assert s == m * d + delta * C and h == m * g + delta * D
                                assert (
                                    C * g - D * d == 1
                                    and 0 < h + delta < s
                                    and delta >= 0
                                )
                            count += 1
        self.assertEqual(count, 124572)

    def test_invalid(self):
        for row in [
            (3, 4, 1, 7, 2),
            (3, 6, 2, 12, 4),
            (3, 2, 2, 5, 2),
            (2, 3, 1, 7, 2),
            (3, 5, 2, 7, 1),
            (3, 5, 2, 7, 4),
        ]:
            self.assertRaises(ValueError, Stretched, *row)
        self.assertRaises(ValueError, Neighbor, 3, 7, 4, 12, 7)
        for row in [(8, 3, 3, 1), (8, 0, 3, 2), (0, 0, 1, 1)]:
            self.assertRaises(ValueError, list, split(*row))
        P = family(2)
        for i in (-1, True, 2.0, P.count):
            self.assertRaises(IndexError, tile, P, i)
        self.assertRaises(TypeError, tile, object(), 0)

    def test_shadow(self):
        # A direct caller can shadow an instance method on a frozen object.
        from track_stretch_code import write

        P = family(2)
        raw = (P.upper, P.height, P.a, P.b, P.count)
        object.__setattr__(P, "p", 0)
        object.__setattr__(P, "__post_init__", lambda: None)
        self.assertFalse(verify(*raw, P))
        self.assertRaises(ValueError, tile, P, 0)
        self.assertRaises(ValueError, write, *raw, P)

    def test_opening(self):
        P = family(2)
        raw = P.upper, P.height, P.a, P.b, P.count
        self.assertEqual(raw, (25160, 2847, 121, 129, 4589))
        self.assertTrue(verify(*raw, P))
        self.assertFalse(decide(25159, *raw[1:]).fits)
        self.assertEqual(list(pieces(P)), [(1, 5, 2)])
        self.assertEqual(tile(P, 3000), (16515, 1355, 129, 121))
        self.assertEqual(
            tile(replace(P, transpose=True), 3000), (1355, 16515, 121, 129)
        )

    def test_false_dilation_fallback(self):
        # Every direct lookup must stay out of the explicit array constructor.
        with patch("track_arrays.full", side_effect=AssertionError("expansion")):
            for E in (2, 3, 81, 2**80 + 3):
                P = family(E)
                self.assertFalse(P.direct)
                for j in (0, P.count // 2, P.count - 1):
                    x, y, w, v = tile(P, j)
                    self.assertLessEqual(x + w, P.upper)
                    self.assertLessEqual(y + v, P.height)

    def test_signed(self):
        for k, d, g, s, h in [
            (3, 5, 2, 8, 3),
            (3, 7, 4, 12, 7),
            (3, 8, 3, 13, 5),
            (3, 13, 5, 21, 8),
        ]:
            A = Stretched(k, d, g, s, h)
            self.assertLessEqual(abs(A.delta), 1)
            for z in range(A.bot, A.top + 1):
                for x in range(s):
                    self.assertEqual(A.CF(z, x, k - 1, k * s), A.count(z))
            n = k * s - h
            for rank in range(n - 2, n + 2):
                self.assertEqual(
                    sum(A.G(E, rank, k * s - 1) for E in range(A.bot, A.top + 1)),
                    (d - 1) * (rank < n) + (rank < n - A.delta),
                )


if __name__ == "__main__":
    unittest.main()
