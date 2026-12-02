"""Check the deterministic corruption bound against an explicit witness tree."""

import itertools
import random
import unittest

from path_advice import approximate_certificate, compile_paths
from overlap import Split


def path(tree, x):
    mask = 0
    while isinstance(tree, Split):
        assert not mask & tree.variable
        mask |= tree.variable
        tree = tree.one if x & tree.variable else tree.zero
    return mask


class PathAdviceTests(unittest.TestCase):
    def test_certificates_on_xor_of_majorities(self):
        def target(x):
            return int((x & 7).bit_count() >= 2) ^ int((x >> 3).bit_count() >= 2)

        for x in range(64):
            hint = approximate_certificate(target, 6, x, 0.05, 0.01, rng=random.Random(x))
            for shift in (0, 3):
                triple = (x >> shift) & 7
                if triple.bit_count() in (1, 2):
                    minority = triple if triple.bit_count() == 1 else 7 ^ triple
                    self.assertFalse(hint & (minority << shift))
            completions = [z for z in range(64) if not (x ^ z) & hint]
            self.assertTrue(all(target(x) == target(z) for z in completions))

    def test_all_three_bit_oracles_and_anchors(self):
        for truth in range(256):
            def target(x):
                return (truth >> x) & 1
            for x in range(8):
                hint = approximate_certificate(target, 3, x, 0.1, 0.01,
                                               rng=random.Random(8 * truth + x))
                self.assertTrue(all(target(z) == target(x) for z in range(8)
                                    if not (z ^ x) & hint))

    def test_all_width_two_hints_on_two_bits(self):
        for truth in range(16):
            labels = [(truth >> x) & 1 for x in range(4)]
            witness = compile_paths([(x, y, 3) for x, y in enumerate(labels)], 2, 2)
            for masks in itertools.product(range(4), repeat=4):
                rows = [(x, y, masks[x]) for x, y in enumerate(labels)]
                tree = compile_paths(rows, 2, 2)
                bad = sum(bool(path(witness, x) & ~hint) for x, _, hint in rows)
                self.assertLessEqual(sum(tree(x) != y for x, y, _ in rows), 3 * bad)

    def test_perfect_hints_with_junk_and_damaged_records(self):
        rng = random.Random(57)
        rows = []
        for x in range(256):
            address = x & 3
            bit = 1 << (address + 2)
            hint = 3 | bit | (1 << rng.randrange(8))
            rows.append((x, int(bool(x & bit)), hint))
        exact = compile_paths(rows, 8, 4)
        self.assertTrue(all(exact(x) == y for x, y, _ in rows))
        for corrupt in (1, 3, 7, 15):
            noisy = list(rows)
            for i in rng.sample(range(len(rows)), corrupt):
                x, y, _ = rows[i]
                noisy[i] = (x, 1-y, 0)
            tree = compile_paths(noisy, 8, 4)
            self.assertLessEqual(sum(tree(x) != y for x,y,_ in noisy), 5 * corrupt)
            self.assertTrue(all(path(tree,x).bit_count() <= 4 for x in range(256)))


if __name__ == '__main__':
    unittest.main()
