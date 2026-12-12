"""Affine restrictions, private guards, and conditional counting."""

from random import Random
from unittest import TestCase

from affine import affine_code, echelon, guard_bits, isolate, parity, protected, recover, solve
from reduction import RowCode, Target, bits
from spectrum import indicators


def signs(table, character):
    coeffs = [1 - 2*parity(character & c) for c in table]
    half = 1
    while half < len(coeffs):
        for i in range(0, len(coeffs), 2*half):
            for j in range(i, i+half):
                a, b = coeffs[j], coeffs[j+half]
                coeffs[j], coeffs[j+half] = a+b, a-b
        half *= 2
    return coeffs


class AffineTests(TestCase):
    @classmethod
    def setUpClass(cls):
        cls.small = affine_code(1)
        cls.code = affine_code(2)

    def test_all_linear_characters(self):
        for b, code in enumerate((self.small, self.code), 1):
            for character in range(1, 1 << b):
                coeffs = signs(code.table, character)
                self.assertEqual(set(map(abs, coeffs)), {1 << (4*b)})
            # Inversion lower bound on every color fiber, all ranks through b.
            self.assertLess(((1 << b)-1)*(1 << b), 1 << (4*b))
        for mask in range(1, 256):
            pairs = {(parity(mask & x), c) for x, c in enumerate(self.small.table)}
            self.assertEqual(len(pairs), 4)

    def test_triangular_system(self):
        o = Target(2, ((0, 1),), self.code, 2, 1, 3, list_limit=1)
        # Two coupled word constraints, also depending on the private guards.
        eqs = [(1 | (1 << 3) | (1 << 16) | (1 << 33), 0),
               ((1 << 16) | (1 << 27) | (1 << 32), 1)]
        rows = echelon(o.n, eqs)
        self.assertEqual(set(rows), {0, 16})
        rng = Random(605)
        for _ in range(64):
            x = solve(rows, rng.getrandbits(o.n) & ~(1 << 34))
            refined, marked = protected(o, eqs, x, header=1)
            self.assertFalse(marked)
            record = isolate(o, refined, marked, x)
            self.assertIsNotNone(record)
            self.assertEqual(recover(o, refined, record), x)
            self.assertTrue(o.success(0, record.image))
            self.assertTrue(all(parity(m & record.image) == r for m, r in eqs))
        with self.assertRaises(ValueError):
            echelon(4, [(3, 1), (6, 0), (5, 0)])

    def test_prevent_double_success(self):
        # Directly changing the free guards of event 1 would also
        # switch on event 0. Protecting its header rules this out.
        o = Target(0, ((), (), ()), self.small, 0, 1, 28)
        eqs = [((1 << j) | (1 << (28+j)), 0) for j in range(28)]
        first = echelon(o.n, eqs)
        naive = solve(first, guard_bits(o, 1))
        self.assertEqual(indicators(o, naive), 3)
        refined, marked = protected(o, eqs, 0)
        self.assertEqual(marked, (0,))
        self.assertEqual(len(refined), 35)
        result = isolate(o, refined, marked, 0)
        self.assertEqual((result.active, indicators(o, result.image)), (2, 4))
        self.assertEqual(recover(o, refined, result), 0)
        self.assertIsNone(isolate(o, refined, marked, guard_bits(o, 2)))

    def test_full_pin_margins_and_cascade(self):
        # b=2, A=64, k=1, D=128, m=M=1024, Δ=4, ℓ=1, h=2.
        # Any 64 rows miss >=768 terms. Both pin inequalities are tight.
        m, d, guards = 1024, 128, 64
        o = Target(256, tuple((i//4,) for i in range(m)), self.code,
                   2, guards, guards, list_limit=1)
        self.assertEqual(8*d, m)
        self.assertEqual(4*d*4, m*o.h)
        self.assertGreaterEqual(m-64*4, m//2)
        self.assertEqual(o.n, 101888)
        self.assertEqual(o.W, 143)
        self.assertGreaterEqual(guards, 4*(32*m-1).bit_length())
        start = o.nrows*o.code.length
        # Event 0 initially has 32 pivots and event 1 only 31.
        # Revealing guard zero of the first event forces one new
        # pivot in event 1, so this second event must also be marked.
        eqs = [((1 << start) | (1 << (start+guards+31)), 0)]
        eqs += [(1 << (start+i), 0) for i in range(1, 32)]
        eqs += [(1 << (start+guards+i), 0) for i in range(31)]
        self.assertLessEqual(len(eqs), d//2)
        refined, marked = protected(o, eqs, 0)
        self.assertEqual(marked, (0, 1))
        self.assertEqual(len(refined), 64)
        actual = isolate(o, refined, marked, 0)
        self.assertEqual(indicators(o, actual.image), 1 << actual.active)
        self.assertEqual(recover(o, refined, actual), 0)

    def test_injection_per_cell(self):
        code = RowCode(1, 0, 1, (0, 0), (0,))
        o = Target(0, ((), (), ()), code, 0, 1, 4)
        checked = 0
        for mask in range(1, 32):
            for rhs in (0, 1):
                eqs = [(mask, rhs)]
                pairs = set()
                for x in range(1 << o.n):
                    if parity(x & mask) != rhs:
                        continue
                    refined, marked = protected(o, eqs, x, header=1)
                    record = isolate(o, refined, marked, x)
                    if record is not None:
                        self.assertNotIn((record.image, record.saved), pairs)
                        pairs.add((record.image, record.saved))
                        self.assertEqual(recover(o, refined, record), x)
                        checked += 1
        self.assertGreater(checked, 80000)
