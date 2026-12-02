import random
import unittest

from sketch_queries import learn_from_sketch_queries, learn_sparse_sketch, recover_sketch


class SketchQueryTests(unittest.TestCase):
    def test_hidden_dense_rank_two_table(self):
        masks = (0b11100101, 0b01011100)
        def oracle(x):
            return int(all((x & mask).bit_count() % 2 for mask in masks))
        recovered = recover_sketch(oracle, 8, 2, random.Random(49))
        self.assertIsNotNone(recovered)
        cols, labels = recovered
        for x in range(256):
            syndrome = 0
            for i,c in enumerate(cols):
                if x >> i & 1:
                    syndrome ^= c
            self.assertEqual(labels[syndrome], oracle(x))
        tree = learn_from_sketch_queries(oracle, 8, 2, 256, 0.1, random.Random(49))
        self.assertLessEqual(sum(tree(x)!=oracle(x) for x in range(256)), 25)

    def test_rare_unknown_rank_and_nonrare_parallel_fibers(self):
        tree = learn_sparse_sketch(lambda x: int(x == 1023), 10, 1, 11, 0.1,
                                   random.Random(21))
        self.assertEqual(tree.label, 0)
        def oracle(x):
            return (x & 5).bit_count() % 2
        tree = learn_sparse_sketch(oracle, 5, 1, 4, 0.1, random.Random(22))
        self.assertEqual([tree(x) for x in range(32)], [oracle(x) for x in range(32)])
