"""Run with python3 -m unittest -v test_indexed_labels."""

from fractions import Fraction
import random
import unittest

from indexed_labels import candidate_tree, decode_tree, indexed_oracle, learn_indexed
from indexed_labels import certify_cells, multiclass_from_binary, _reduced_prefix
from orbit_learner import Tree


def branch(bit, zero, one):
    return Tree(bit=bit, zero=zero, one=one)


def enumerate_queries(bits, emit, seen=0):
    if not bits:
        return emit(seen)
    mask = 1 << bits[0]
    return branch(bits[0], enumerate_queries(bits[1:], emit, seen),
                  enumerate_queries(bits[1:], emit, seen | mask))


def fixture_label(x):
    return ((0, 2), (1, 3))[x & 1][(x >> 1) & 1]


def fixture_hypothesis():
    def side(first):
        candidates = ((0, 1, 2), (1, 2, 3))[first]
        bits = tuple(2 + 2 * block + i for block in candidates for i in (0, 1))

        def emit(seen):
            labels = []
            for x in (first, first | 2):
                block = seen >> (2 + 2 * fixture_label(x)) & 3
                labels.append(1 - 2 * (block.bit_count() & 1))
            if labels[0] == labels[1]:
                return Tree(label=labels[0])
            return branch(1, Tree(label=labels[0]), Tree(label=labels[1]))

        return enumerate_queries(bits, emit)

    return branch(0, side(0), side(1))


class IndexedLabelTests(unittest.TestCase):
    def test_conditional_reduction_with_explicit_binary_learner(self):
        calls = []
        n, m = 2, 3
        def label(x):
            return (0, 1, 2, 1)[x]

        def learner(dimension, oracle, size, eta):
            w = (dimension - n) // m
            calls.append((w, size, eta))
            def subtree(x):
                start = n + w * label(x)
                return enumerate_queries(tuple(range(start, start + w)),
                                         lambda mask: Tree(label=oracle(x | mask)))
            return enumerate_queries((0, 1), subtree)

        result = multiclass_from_binary(n, m, 4, Fraction(1, 4), label,
                                       learner, random.Random(1))
        self.assertEqual(len(calls), 4)
        self.assertEqual([result(x) for x in range(4)], [label(x) for x in range(4)])

    def test_read_once_pruning_and_clause_certification(self):
        repeat = branch(0, branch(0, Tree(label=-1), Tree(label=1)), Tree(label=1))
        reduced = _reduced_prefix(repeat, 1)
        self.assertEqual([reduced(x) for x in (0, 1)], [-1, 1])
        # 0*, 10, 11 using least-significant bit first.
        cells = [(1, 0), (3, 1), (3, 3)]
        proposal = branch(0, Tree(label=0), Tree(label=1))
        certified = certify_cells(2, cells, proposal)
        self.assertEqual([certified(x) for x in range(4)], [0, 1, 0, -1])
        self.assertEqual(certified.leaves(), 3)

    def test_encoder_and_x_dependent_ambiguous_candidates(self):
        calls = []

        def queried(x):
            calls.append(x)
            return fixture_label(x)

        encoded = indexed_oracle(2, 4, 2, queried)
        hypothesis = fixture_hypothesis()
        for point in range(1 << 10):
            self.assertEqual(encoded(point), hypothesis(point))
        self.assertEqual(calls, [point & 3 for point in range(1 << 10)])
        candidates = candidate_tree(2, 4, 2, hypothesis, 8, 0)
        self.assertEqual(candidates.leaves(), 2)
        self.assertEqual([candidates(x) for x in range(4)],
                         [(0, 1, 2), (1, 2, 3), (0, 1, 2), (1, 2, 3)])

        def check_no_repeats(node, seen):
            if node.bit >= 0:
                self.assertLess(node.bit, 2)
                self.assertNotIn(node.bit, seen)
                for child in (node.zero, node.one):
                    check_no_repeats(child, seen | {node.bit})

        for seed in range(1 << 8):
            decoder = decode_tree(2, 4, 2, hypothesis, 8, random.Random(seed),
                                  mask_seed=seed)
            self.assertEqual([decoder(x) for x in range(4)], list(map(fixture_label, range(4))))
            self.assertLessEqual(decoder.leaves(), hypothesis.leaves()**5)
            check_no_repeats(decoder, set())

    def test_depth_cap_and_repeated_queries(self):
        leaf = Tree(label=1)
        last = branch(2, leaf, leaf)
        repeated_mask = branch(1, last, last)
        first_mask = branch(1, repeated_mask, repeated_mask)
        repeated_x = branch(0, first_mask, first_mask)
        hypothesis = branch(0, repeated_x, repeated_x)
        clipped = candidate_tree(1, 1, 2, hypothesis, 4, 0)
        complete = candidate_tree(1, 1, 2, hypothesis, 5, 0)
        self.assertEqual([clipped(x) for x in range(2)], [(), ()])
        self.assertEqual([complete(x) for x in range(2)], [(0,), (0,)])
        self.assertEqual(complete.leaves(), 2)
        for child in (complete.zero, complete.one):
            self.assertEqual(child.bit, -1)

    def test_invalid_code_and_empty_candidate_default(self):
        hypothesis = enumerate_queries(
            (0, 1, 2),
            lambda seen: Tree(label=1 - 2 * ((seen & 6).bit_count() & 1)),
        )

        class AllZeroMasks:
            def getrandbits(self, width):
                return 0

        # Candidate order (0,1,2) has no index with code 11. Comparing against
        # the two translated masks nevertheless yields 11 for this bad H.
        invalid = decode_tree(0, 3, 1, hypothesis, 3, AllZeroMasks(), default=2)
        empty = decode_tree(0, 3, 1, hypothesis, 2, AllZeroMasks(), default=1)
        self.assertEqual(invalid(0), 2)
        self.assertEqual(empty(0), 1)

    def test_wrapper_calls_binary_learner(self):
        def learner(dimension, oracle):
            self.assertEqual(dimension, 10)
            self.assertEqual(oracle(1 << 2), -1)
            return fixture_hypothesis()

        decoder = learn_indexed(2, 4, 2, fixture_label, learner, 8, random.Random(7))
        self.assertEqual([decoder(x) for x in range(4)], [0, 1, 2, 3])


if __name__ == "__main__":
    unittest.main()
