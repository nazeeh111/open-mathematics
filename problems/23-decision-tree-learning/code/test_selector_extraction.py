"""Exhaustive checks of edge deletion, clique extension and decoder noise."""
import unittest
from itertools import combinations, product


def cliques(parts, edges):
    return [choice for choice in product(*parts)
            if all(pair in edges for pair in combinations(choice, 2))]


class SelectorExtraction(unittest.TestCase):
    def test_extension_and_deletion_on_all_small_graphs(self):
        parts = [(0, 1), (2, 3), (4, 5)]
        possible = [edge for left, right in combinations(parts, 2)
                    for edge in product(left, right)]
        for bits in range(1 << len(possible)):
            edges = {edge for i, edge in enumerate(possible) if bits & (1 << i)}
            extendible = {edge for c in cliques(parts, edges) for edge in combinations(c, 2)}
            self.assertFalse(cliques(parts, edges - extendible))
            for edge in edges:
                u, v = edge
                residual = [[x for x in part if tuple(sorted((x, u))) in edges
                             and tuple(sorted((x, v))) in edges]
                            for part in parts if u not in part and v not in part]
                self.assertEqual(bool(cliques(residual, edges)), edge in extendible)

    def test_surviving_witnesses_keep_their_validity(self):
        # Triangle plus a fourth edge outside every triangle.
        edges = {(0, 2), (0, 4), (2, 4), (1, 3)}
        deleted = {(0, 2), (0, 4), (2, 4)}
        labels = sorted(edges)
        for symbols in product(range(2), repeat=4):
            for column, cover in product(range(2), range(16)):
                def valid(i, graph):
                    return (labels[i] in graph and symbols[i] == column
                            and bool(cover & (1 << i)))
                old = {i for i in range(4) if valid(i, edges)}
                new = {i for i in range(4) if valid(i, edges - deleted)}
                self.assertEqual(new, {i for i in old if labels[i] not in deleted})

    def test_noisy_paired_masks(self):
        # Four single-bit blocks, four possible selected labels.
        for label in range(4):
            for corrupted in range(16):
                def observed(mask):
                    return ((mask >> label) & 1) ^ (mask == corrupted)
                shifts = (0b1010, 0b1100)
                wrong = 0
                for masks in product(range(16), repeat=2):
                    guess = sum((observed(m) ^ observed(m ^ shift)) << i
                                for i, (m, shift) in enumerate(zip(masks, shifts)))
                    wrong += guess != label
                self.assertLessEqual(wrong * 16, 4 * 256)
