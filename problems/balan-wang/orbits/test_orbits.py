"""Regression checks independent of solver tolerances. Uses Python integers."""

import unittest
from copy import deepcopy
from fractions import Fraction
from pathlib import Path

import audit
import floor_audit
import floor_cert
import paley_opt
import rigidity
import scale_audit
import scale_cert
import verify

HERE = Path(__file__).resolve().parent


def sample(name):
    return verify.read(HERE / name / "random-3.json")


class ExactTests(unittest.TestCase):
    def check_bad(self, r, checkers):
        for check in checkers:
            with (
                self.subTest(module=check.__module__),
                self.assertRaises((ArithmeticError, ValueError)),
            ):
                check(deepcopy(r))

    def test_unit(self):
        r = sample("unit")
        verify.verify(r)
        self.assertEqual(audit.check(r), 20)
        a, b, _ = rigidity.bound(r)
        self.assertLess(a, b)
        for field, value in [
            ("upper", r["after"][0]),
            ("den", -5),
            ("contacts", []),
            ("map", [[1] * 3] * 3),
            ("before", [0, 1, [1, 2, 3]]),
        ]:
            self.check_bad({**r, field: value}, (verify.verify, audit.check))
        r["contacts"][0][1] = 0
        self.check_bad(r, (verify.verify, audit.check))

    def test_parseval(self):
        r = sample("scale")
        scale_cert.verify(r)
        self.assertEqual(scale_audit.test(r), 10)
        for field, value in [
            ("hi", -r["hi"]),
            ("lo", 0),
            ("weights", [1, 0, 1, 1, 1]),
            ("contacts", []),
        ]:
            self.check_bad({**r, field: value}, (scale_cert.verify, scale_audit.test))
        r["contacts"][0][0] = [1, 1, 2]
        self.check_bad(r, (scale_cert.verify, scale_audit.test))

    def test_floor(self):
        r = sample("floor")
        floor_cert.verify(r)
        self.assertEqual(floor_audit.check(r, Fraction(9, 10)), 10)
        for field, value in [
            ("floor", [9, 1]),
            ("upper", 0),
            ("full", []),
            ("dual_map", [[1] * 3] * 3),
            ("floor", [1, 1000]),
        ]:
            self.check_bad({**r, field: value}, (floor_cert.verify, floor_audit.check))
        r["full"][0][0] = [1, 2, 3]
        self.check_bad(r, (floor_cert.verify, floor_audit.check))

    def test_known_probe(self):
        # The exact upper test is diagonal in this small example.
        A = [[1, 0], [0, 1], [-1, -1]]
        G = [[2, 0], [-1, 2]]
        C = verify.multiply(A, G)
        contacts = [[[1, 2], 5, [1, 0]], [[0, 2], 1, [-1, 2]], [[0, 1], 1, [-1, -2]]]
        scale, S, T = verify.ingredients(C, contacts)
        difference = [
            [
                400 * (Fraction(9 * x, 16) - Fraction(y, scale))
                for x, y in zip(r, s, strict=True)
            ]
            for r, s in zip(S, T, strict=True)
        ]
        self.assertEqual(difference, [[327, 0], [0, 8]])

    def test_unique_orbit(self):
        rec = verify.read(paley_opt.PALEY / "p17.json")
        active = rec["representatives"]
        self.assertIn("tied=1", paley_opt.large(17, active, [], rec))
        with self.assertRaisesRegex(ValueError, "tie"):
            paley_opt.large(17, [*active, rec["witness"]], [], rec)
        with self.assertRaisesRegex(ValueError, "endpoints"):
            paley_opt.large(17, active, [], {**rec, "lo": rec["lo"] - 1})

    def test_paley(self):
        self.assertIn("active=5", paley_opt.small(5))
        c = paley_opt.seidel(17)
        args = (135043287, 135043288, 10**10)
        self.assertEqual(paley_opt.light(17, c, 131807, 11, *args), 14542)
        with self.assertRaises(ValueError):
            paley_opt.light(17, c, 131807, 0, *args)
        # A legitimate exterior label that gives the opposite slope.
        with self.assertRaises(ValueError):
            paley_opt.light(17, c, 131807, 5, *args)


if __name__ == "__main__":
    unittest.main()
