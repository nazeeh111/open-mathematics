"""Exhaustive checks of the two-point field examples."""

from fractions import Fraction
from itertools import combinations, product
import random
import unittest

from restriction_compiler import Pins, RestrictionCompiler, field_product, sample_pins


class RestrictionCompilerTests(unittest.TestCase):
    def test_lifted_problem_and_restriction(self):
        from restriction_compiler import learn_via_resistant_targets
        from orbit_learner import Tree
        calls = []
        def learner(f, n, size, e):
            calls.append((n, size, e))
            self.assertEqual(f(0), 1)
            self.assertEqual(f(1 << (n-1)), 0)
            self.assertEqual(f(1 << (n-1) | 1), 1)
            self.assertEqual(f(1 << (n-1) | 1 << (n-2) | 1), 0)
            good = Tree(bit=0, zero=Tree(), one=Tree(label=1))
            return Tree(bit=n-1, zero=Tree(), one=Tree(bit=n-2, zero=good, one=Tree()))
        tree = learn_via_resistant_targets(lambda x: x & 1, 1, 2, Fraction(1, 4),
                                           learner, rng=random.Random(41))
        self.assertEqual(len(calls), 4)
        self.assertEqual(calls[0][2], Fraction(1, 256))
        self.assertEqual([tree(0), tree(1)], [0, 1])

    def test_extension_field_and_lines(self):
        self.assertEqual(field_product(2, 2, 4, 0b111), 3)
        for g, modulus in [(0, 0x13), (1, 0x25)]:
            c = RestrictionCompiler(2, 3, modulus, g)
            planes = 1 << g
            lines = [c.line(address) for address in range(4*planes)]
            self.assertEqual(len(set(lines)), len(lines))
            self.assertTrue(all(line.bit_count() == 2 for line in lines))
            for i in range(c.d):
                self.assertEqual(sum(line >> i & 1 for line in lines), 2)
            for i, j in combinations(range(c.d), 2):
                pair = (1 << i) | (1 << j)
                both = sum(line & pair == pair for line in lines)
                self.assertEqual(both, int(i//4 == j//4 and i//2 != j//2))
                hits = sum(bool(line & pair) for line in lines)
                self.assertGreaterEqual(Fraction(hits, len(lines)), Fraction(1, 2*planes))

    def test_universal_rows_and_compatible_equality(self):
        for g, modulus in [(0, 0x13), (1, 0x25)]:
            c = RestrictionCompiler(2, 3, modulus, g)
            # Each witness consists of the full address and data equal to that row.
            witnesses = [(a << c.d) | c.row(a) for a in range(1 << (2*c.M))]
            for count in range(c.q+1):
                for bits in combinations(range(c.d), count):
                    projections = {tuple(w >> i & 1 for i in bits) for w in witnesses}
                    self.assertEqual(len(projections), 1 << count)
            # Column 0 equals x_0, so the stronger mixed-pin property fails.
            self.assertTrue(all((w & 1) == (w >> (c.d+c.M) & 1) for w in witnesses))
            for w in witnesses:
                self.assertEqual(c(w), 1 ^ ((w >> c.d).bit_count() % 2))

    def test_selector_influences_and_equality_approximation(self):
        c = RestrictionCompiler(2, 3, 0x13)
        labels = [c(w) for w in range(1 << c.width)]
        counts = [sum(value != labels[w ^ (1 << i)] for w, value in enumerate(labels))
                  for i in range(c.width)]
        self.assertEqual(counts[:c.d], [2560]*4)
        self.assertEqual(counts[c.d:], [5792, 5712, 7760, 7760, 7680, 7744, 7744, 7808, 4064])
        mistakes = 0
        query_depth = 0
        for w, label in enumerate(labels):
            selectors = w >> c.d
            mode = selectors >> (2*c.M)
            address = selectors & ((1 << (2*c.M))-1)
            query_depth += 2*c.M + 1
            if mode:
                query_depth += c.q
            else:
                mistakes += label != (selectors.bit_count() % 2)
                diff = (w & ((1 << c.d)-1)) ^ c.row(address)
                query_depth += (diff & -diff).bit_length() if diff else c.d
        self.assertEqual(Fraction(mistakes, len(labels)), Fraction(1, 2 << c.d))
        self.assertEqual(Fraction(query_depth, len(labels)),
                         2*c.M + 1 + Fraction(c.q, 2) + 1 - Fraction(1, 1 << c.d))

    def test_random_coordinate_pinning(self):
        self.assertEqual(sample_pins(5, 0).mask, 0)
        self.assertEqual(sample_pins(5, 1).mask, 31)
        rng1, rng2 = random.Random(2), random.Random(2)
        self.assertEqual(sample_pins(8, Fraction(1, 3), rng=rng1),
                         sample_pins(8, Fraction(1, 3), rng=rng2))
        # Exact unconditional error and contracted mean depth at theta=1/2.
        theta = Fraction(1, 2)
        target = lambda w: (w & 1) & (w >> 1 & 1)
        expected_error = expected_depth = 0
        for values in product((None, 0, 1), repeat=2):
            mask = sum(1 << i for i,b in enumerate(values) if b is not None)
            ones = sum(1 << i for i,b in enumerate(values) if b == 1)
            pins = Pins(mask, ones)
            mass = (theta/2)**mask.bit_count() * (1-theta)**(2-mask.bit_count())
            for w in range(4):
                # The two-bit AND tests bit 0 then tests bit 1 if needed.
                full = pins.apply(w)
                depth = int(not mask & 1) + int(bool(full & 1) and not mask & 2)
                expected_error += mass * pins.restrict(target)(w)/4
                expected_depth += mass * depth/4
        self.assertEqual(expected_error, Fraction(1, 4))
        self.assertEqual(expected_depth, (1-theta)*Fraction(3, 2))


if __name__ == '__main__':
    unittest.main()
