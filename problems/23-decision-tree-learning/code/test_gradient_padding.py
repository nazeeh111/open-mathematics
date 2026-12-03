import itertools
import unittest
from collections import Counter

from address_mask import AddressMatrix
from gradient_padding import freeze, gadget, padding_matrix
from orbit_learner import Tree


class GradientPadding(unittest.TestCase):
    def test_parameters(self):
        for n in (1, 2, 5, 100, 100000):
            a = padding_matrix(n)
            r = len(a.columns)
            self.assertEqual(a.rank_after_deleting(set()), a.dimension)
            self.assertLessEqual(n+r+(1 << a.dimension), 1 << (r//32))

    def test_restricted_gradient_and_spectrum(self):
        a = AddressMatrix(2, (1, 2, 3))
        for pinned_raw, pinned_y in (({}, {}), ({1: 1}, {2: 1}), ({}, {0: 0, 3: 1})):
            raw = [i for i in range(3) if i not in pinned_raw]
            words = [x for x in range(8) if all((x>>i)&1 == v for i,v in pinned_raw.items())]
            ys = [y for y in range(16) if all((y>>i)&1 == v for i,v in pinned_y.items())]
            counts = {}
            allowed = {sum((((t&a.columns[i]).bit_count()%2)<<i) for i in raw)
                       for t in range(4)}
            for y in ys:
                for raw_mask in range(8):
                    if raw_mask in allowed or any(raw_mask & (1<<i) for i in pinned_raw):
                        continue
                    coefficient = sum((-1)**(gadget(a, x|(y<<3)) ^ ((x&raw_mask).bit_count()%2))
                                      for x in words)
                    self.assertEqual(coefficient, 0)
                for x in words:
                    loc = a.address(x)
                    kept = [i for i in raw if loc ^ a.columns[i] not in pinned_y]
                    value = gadget(a, x | (y<<3))
                    mask = tuple(value ^ gadget(a,(x^(1<<i))|(y<<3)) for i in kept)
                    counts.setdefault((loc,value,len(kept)),Counter())[mask] += 1
            for (_,_,k), hist in counts.items():
                self.assertEqual(set(hist),set(itertools.product(range(2),repeat=k)))
                self.assertEqual(len(set(hist.values())),1)

    def test_freeze_with_interleaved_queries(self):
        literal = Tree(bit=0,zero=Tree(label=0),one=Tree(label=1))
        tree = Tree(bit=2,zero=literal,one=Tree(bit=1,zero=literal,one=Tree(label=1)))
        for aux in range(4):
            for correction in (0,1):
                restricted = freeze(tree,1,aux,correction)
                for x in (0,1):
                    self.assertEqual(restricted(x), tree(x | (aux<<1)) ^ correction)
