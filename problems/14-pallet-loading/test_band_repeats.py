"""Regressions for the decision, binary syntax, and boundary arithmetic."""

from dataclasses import replace
from unittest import TestCase

import band_repeats as br


class BandTests(TestCase):
    def test_exact(self):
        a = (160418, 5367, 301, 326, 8774)
        d = br.decide(*a)
        self.assertTrue(d.fits)
        self.assertEqual(d.witness.d, 26)
        self.assertTrue(br.verify(*a, d.witness))
        self.assertFalse(br.decide(a[0] - 1, *a[1:]).fits)
        self.assertTrue(br.decide(a[0], a[1] + 24, *a[2:]).fits)
        self.assertFalse(br.verify(a[0] - 1, *a[1:], d.witness))
        self.assertFalse(br.verify(*a, None))
        self.assertFalse(br.verify(*a, object.__new__(br.Plan)))
        self.assertFalse(br.verify(*a, replace(d.witness, transpose=True)))
        for index in (-1, 8774, False, 1.5):
            with self.assertRaises(IndexError):
                d.witness.tile(index)

    def test_input(self):
        for args in ((0, 2, 3, 4, 5), (True, 2, 3, 4, 5), (1, 2, 3.0, 4, 5)):
            with self.assertRaises(ValueError):
                br.decide(*args)
        for args in (
            (5, 5, 2, 2, 4),
            (84509, 4910, 161, 169, 15250),
            (451, 85, 2, 3, 10),
            (101, 35, 7, 8, 21),
        ):
            self.assertIsNone(br.decide(*args))
        self.assertIsNone(br.profile(12, 12))
        with self.assertRaises(ValueError):
            br.Plan(7, 10, 41, 13, 12, 301, 326, 1)

    def test_code(self):
        d = (5367, 160418, 326, 301, 8774)
        w = br.decide(*d).witness
        self.assertTrue(w.transpose)
        bits = br.encode(*d, w)
        self.assertEqual(len(bits), 1 + 5 * max(d).bit_length())
        self.assertEqual(br.read(*d, bits), w)
        for bad in (
            None,
            bits[:-1],
            bits + "1",
            "x" + bits[1:],
            "0" + bits[1:],
            "0" * len(bits),
            bits.encode(),
        ):
            self.assertIsNone(br.read(*d, bad))
        for index in range(len(bits)):
            test = bits[:index] + str(1 - int(bits[index])) + bits[index + 1 :]
            got = br.read(*d, test)
            self.assertTrue(got is None or br.verify(*d, got))

    def test_room(self):
        p = br.Plan(7, 10, 11, 5, 4, 11, 12)
        args = p.width, p.height, 11, 12, p.count - 1
        self.assertTrue(br.verify(*args, p))
        self.assertEqual(br.read(*args, br.encode(*args, p)), p)
        self.assertFalse(br.verify(*args[:4], p.count + 1, p))

    def test_division(self):
        self.assertEqual(br.profile(7, 10).groups(1), ((0, 1, 1), (1, 1, 0)))
        self.assertEqual(br.profile(8, 12).groups(1), ((0, 2, 1), (2, 1, 0)))
        self.assertIsNone(br.profile(9, 22))
        self.assertEqual(br.profile(5, 11).saving(23), 6)
        self.assertTrue(br.supported(7, 10, 10**500 + 2))

    def test_all_extended(self):
        for k, e, j in ((3, 5, 3), (4, 7, 5)):
            f = k * e + j
            s = (k - 1) * (f - 1) - e
            spec = br.profile(f, s)
            self.assertIsNotNone(spec)
            self.assertGreater(max(1, spec.B - k * j), k - 2)
            groups = spec.groups(1)
            self.assertTrue(all(z > 0 for i, n, z in groups))
            self.assertTrue(br.supported(f, s, 10**500 + 5))
        self.assertIsNone(br.profile(16, 26).groups(1))

    def test_shortest_case(self):
        p = br.Plan(7, 10, 1, 12, 11, 12, 13)
        self.assertEqual(p.d, 1)
        self.assertEqual(p.tile(0), (0, 0, 13, 12))
        self.assertEqual(p.tile(p.count - 1), (132, p.height - 13, 12, 13))


if __name__ == "__main__":
    import unittest

    unittest.main()
