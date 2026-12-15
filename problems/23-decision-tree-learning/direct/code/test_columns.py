"""Compare the dynamic program with binary elimination and complete messages."""
from random import Random
from unittest import TestCase

from local_tests import Local, Test as MaskTest, attainable_patterns, possible_by_columns
from replay import example, small


class Columns(TestCase):
    def test_joint(self):
        for instance in (small(False), small(True)):
            for test in instance.tests(2):
                self.assertEqual(possible_by_columns(instance, test),
                                 any(instance.passes(x, test) for x in (0, 1)))

    def test_repeated_coordinates(self):
        rng = Random(147)
        for omitted in (None, 5):
            ins = example(omit=omitted)
            for _ in range(256):
                blocks = tuple((b, (rng.randrange(16), rng.randrange(16)))
                               for b in rng.sample(range(3), rng.randrange(4)))
                clauses = tuple(rng.sample(range(len(ins.clauses)), rng.randrange(5)))
                test = MaskTest(blocks, clauses)
                truth = any(ins.passes(x, test) for x in range(8))
                self.assertEqual(possible_by_columns(ins, test), truth)
                self.assertEqual(ins.locally_possible(test), truth)
                self.assertLessEqual(len(attainable_patterns(ins, test)), 8)

    def test_many_variables(self):
        # An exhaustive loop over full messages would make this test infeasible.
        m = 257
        ins = Local(m, ((1, -1, 1), (257,), (-257,), (-2, 4)), (1, (1 << m)-1),
                    ((0, 1, 0), (1, 0, 1)), 2, tuple((i % 2,) for i in range(8)))
        for k in range(16):
            clauses = tuple(i for i in range(4) if k >> i & 1)
            test = MaskTest(((0, (1,)), (1, (2,))), clauses)
            self.assertEqual(possible_by_columns(ins, test), k & 6 != 6)
            self.assertEqual(ins.locally_possible(test), k & 6 != 6)
            self.assertLessEqual(len(attainable_patterns(ins, test)), 32)
