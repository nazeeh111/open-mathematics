"""Independent residue and geometric checks, requiring only annulus.py.

Run python3 -B test_annulus.py --full to include all six-tuples of
residues modulo 6 for tile sides 2 and 3. The quick suite also runs
under python3 -B -m unittest test_annulus.
"""

import argparse
import unittest
from itertools import product
from random import Random

from annulus import annulus, verify


def mixed_difference_test(args):
    a, b, w, h, l, r, d, u = args
    W, H = l + w + r, d + h + u
    for m in (a, b):
        coeff = {}
        for x, y, A, B, q in ((0, 0, W, H, 1), (l, d, w, h, -1)):
            for i, j, k in ((0, 0, 1), (A, 0, -1), (0, B, -1), (A, B, 1)):
                key = ((x + i) % m, (y + j) % m)
                coeff[key] = coeff.get(key, 0) + k * q
        if any(coeff.values()):
            return False
    return True


def cases(full=False):
    rng = Random(55)
    # Both zero cases, both needing an extra period on the vertical axis.
    # The remaining hole height cannot be tiled by either tile width.
    yield (3, 7, 21, 1, 42, 42, 42, 42)
    yield (7, 3, 1, 21, 42, 42, 42, 42)
    for a, b in ((1, 2), (1, 3)) + (((2, 3),) if full else ()):
        p = a * b
        for w, h, l, r, d, u in product(range(p), repeat=6):
            yield (a, b, w or p, h or p, 2 * p + l, 2 * p + r, 2 * p + d, 2 * p + u)
    for a, b in (
        (1, 1),
        (1, 7),
        (2, 3),
        (3, 7),
        (5, 7),
        (11, 15),
        (13, 46),
        (2**127 - 1, 2**127),
    ):
        p = a * b
        for i in range(192):
            if i % 3 == 0:
                w, h = rng.randrange(1, p + 1), rng.randrange(1, p + 1)
                ms = [rng.randrange(2 * p, 3 * p) for _ in range(4)]
            elif i % 3 == 1:
                # Both rectangles have a side divisible by each modulus.
                w, h = rng.choice(
                    ((a, b), (p, rng.randint(1, b)), (rng.randint(1, a), p), (b, a))
                )
                ms = [rng.randrange(2 * p, 3 * p) for _ in range(4)]
                c, e = rng.choice(((a, b), (b, a), (p, 1), (1, p)))
                ms[1] += (-w - ms[0] - ms[1]) % c
                ms[3] += (-h - ms[2] - ms[3]) % e
            else:
                w, h = rng.randrange(1, p + 1), rng.randrange(1, p + 1)
                ms = []
                sign1 = rng.choice((0, 1))
                sign2 = rng.choice((0, 1))
                for j in range(4):
                    z = (w, h)[j // 2]
                    residue = (
                        -z * sign1 * b * pow(b, -1, a) - z * sign2 * a * pow(a, -1, b)
                    ) % p
                    ms.append(2 * p + residue)
            yield (a, b, w, h, *ms)


def replay(args, boxes):
    """Rebuild each constant vertical cross section, including the hole."""
    a, b, w, h, left, right, down, up = args
    W, H = left + w + right, down + h + up
    rectangles = [(left, down, w, h)]
    tiles = 0
    for x, y, dx, dy, s, t in boxes:
        assert sorted((s, t)) == sorted((a, b))
        assert dx % s == dy % t == 0 and min(dx, dy) > 0
        tiles += (dx // s) * (dy // t)
        rectangles.append((x, y, dx, dy))
    breaks = sorted({z for x, _, dx, _ in rectangles for z in (x, x + dx)})
    assert (breaks[0], breaks[-1]) == (0, W)
    for cut in breaks[:-1]:
        intervals = sorted((y, y + dy) for x, y, dx, dy in rectangles if x <= cut < x + dx)
        level = 0
        for y0, y1 in intervals:
            assert y0 == level and y1 > y0, (args, cut, intervals)
            level = y1
        assert level == H, (args, cut, level)
    assert tiles * a * b == W * H - w * h
    return tiles


def exercise(full=False):
    if not __debug__:
        raise RuntimeError("run the arithmetic audit with assertions enabled")
    total = yes = most = 0
    for args in cases(full):
        tiles = annulus(*args)
        assert (tiles is not None) == mixed_difference_test(args), args
        total += 1
        if tiles is not None:
            assert verify(args, tiles), args
            assert 1 <= len(tiles) <= 20
            replay(args, tiles)
            assert not verify(args, tiles[:-1])
            assert not verify(args, tiles + (tiles[0],))
            yes += 1
            most = max(most, len(tiles))
    return total, yes, total - yes, most


class AnnulusTests(unittest.TestCase):
    full = False
    centered = (2, 3, 7, 7, 14, 14, 14, 14)

    def test_residues_and_geometry(self):
        actual = exercise(self.full)
        total, yes, no, most = actual
        print(f"cases {total} yes {yes} no {no} largest grid count {most}")
        self.assertEqual(
            actual[:3], (48987, 10228, 38759) if self.full else (2331, 1374, 957)
        )

    def test_one_step(self):
        boxes = annulus(*self.centered)
        self.assertEqual(len(boxes), 4)
        self.assertEqual(replay(self.centered, boxes), 196)
        self.assertIsNone(annulus(2, 3, 7, 7, 15, 13, 14, 14))

    def test_two_extra_periods(self):
        for args in ((3, 7, 21, 1, 42, 42, 42, 42), (7, 3, 1, 21, 42, 42, 42, 42)):
            self.assertEqual(replay(args, annulus(*args)), 424)

    def test_merging_the_two_trims(self):
        args = (3, 7, 21, 1, 42, 42, 42, 42)
        boxes = (
            (0, 0, 105, 21, 3, 7),
            (0, 64, 105, 21, 7, 3),
            (0, 21, 42, 15, 7, 3),
            (0, 36, 42, 28, 3, 7),
            (63, 21, 42, 15, 7, 3),
            (63, 36, 42, 28, 3, 7),
            (42, 21, 21, 21, 3, 7),
            (42, 43, 21, 21, 3, 7),
        )
        self.assertTrue(verify(args, boxes))
        self.assertEqual(replay(args, boxes), 424)

    def test_nested_square(self):
        for q, r in ((0, 0), (1, 7), (1 << 256, 1 << 511)):
            left, up = 14 + 6 * q, 14 + 6 * r
            outside = annulus(2, 3, 7, 7, left, 14, 14, up)
            inner = (
                (left, 14, 4, 3, 2, 3),
                (left + 4, 14, 3, 4, 3, 2),
                (left + 3, 18, 4, 3, 2, 3),
                (left, 17, 3, 4, 3, 2),
            )
            args = (2, 3, 1, 1, left + 3, 17, 17, up + 3)
            self.assertEqual(len(outside + inner), 8)
            self.assertTrue(verify(args, outside + inner))
            self.assertEqual(replay(args, outside + inner), 204 + 35 * (q + r) + 6 * q * r)

    def test_long_gaps(self):
        change = 6 * (1 << 1024)
        args = (2, 3, 7, 7, 14 + change, 14, 14, 14 + change)
        boxes = annulus(*args)
        self.assertEqual(len(boxes), 4)
        self.assertEqual(replay(args, boxes), ((35 + change) ** 2 - 49) // 6)

    def test_outside_domain(self):
        for index, value in ((0, True), (1, 4), (2, 0), (3, 2.5), (4, 11), (5, -1)):
            args = list(self.centered)
            args[index] = value
            with self.assertRaises(ValueError):
                annulus(*args)
            self.assertFalse(verify(args, annulus(*self.centered)))

    def test_bad_records(self):
        args = self.centered
        boxes = annulus(*args)
        for wrong in (None, (), [*boxes], boxes + boxes, boxes * 6):
            self.assertFalse(verify(args, wrong))
        for first in (
            None,
            (),
            list(boxes[0]),
            boxes[0][1:],
            (False,) + boxes[0][1:],
            (-1, 0, 21, 14, 3, 2),
            (0, 0, 21, 14, 1, 1),
            (0, 0, 20, 14, 3, 2),
            (0, 1, 21, 14, 3, 2),
        ):
            self.assertFalse(verify(args, (first,) + boxes[1:]))
        self.assertFalse(verify(None, boxes))
        self.assertFalse(verify(args[:-1], boxes))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--full", action="store_true", help="also exhaust residues for 2 by 3"
    )
    AnnulusTests.full = parser.parse_args().full
    unittest.main(argv=["test_annulus"])
