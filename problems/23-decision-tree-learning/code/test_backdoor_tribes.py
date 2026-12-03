from fractions import Fraction
from functools import lru_cache
import unittest

from backdoor_tribes import optimal_error, backdoor_oracle, gadget_oracle, lookup_mux


class BackdoorTribesTests(unittest.TestCase):
    def test_common_vertex_formula(self):
        for x in range(1<<10):
            c = x & 1
            orig = [(x >> (1+2*i)) & 1 for i in range(4)]
            private = [(x >> (2+2*i)) & 1 for i in range(4)]
            expected = all(c or a or b for a,b in zip(orig, private))
            expected &= not all([c]+orig) or bool(x & 512)
            self.assertEqual(backdoor_oracle(2,x), expected)

    def test_optimum_against_labeled_cube(self):
        m,w = 4,2
        table = tuple(int(all((x>>(2*i)) & 3 for i in range(m))) for x in range(256))
        @lru_cache(None)
        def fit(labels, budget):
            best = min(sum(labels),len(labels)-sum(labels))
            for i in range((len(labels)-1).bit_length()):
                neg = tuple(v for x,v in enumerate(labels) if not (x>>i)&1)
                pos = tuple(v for x,v in enumerate(labels) if (x>>i)&1)
                for j in range(1,budget):
                    best=min(best,fit(neg,j)+fit(pos,budget-j))
            return best
        for b in range(1,10):
            self.assertEqual(optimal_error(m,w,b), Fraction(fit(table,b),256))

    def test_untouched_pair_against_all_affine_predictions(self):
        f = gadget_oracle(lambda x: x & 1,1,1,1)
        for address in (0,1):
            ys=[f((bits<<(2+2*address)) | (address<<1)) for bits in range(4)]
            self.assertEqual(ys,[0,0,0,1])
            self.assertEqual(min(sum((bias ^ ((x&mask).bit_count()%2)) != ys[x]
                                     for x in range(4))
                                 for bias in (0,1) for mask in range(4)),1)
        self.assertEqual(f((1<<6)|1),1)

    def test_public_table_mux(self):
        f = lookup_mux(lambda x: x&1, 1, 2)
        # Evaluate every group address and group key against every public table.
        for addr in range(4):
            for key in range(4):
                for table in range(16):
                    x = (addr<<1) | (key<<(3+2*addr)) | (table<<11)
                    self.assertEqual(f(x), table >> key & 1)
                    self.assertEqual(f(x | (1<<15) | 1),1)

    def test_uniform_three_bit_tables_against_affine(self):
        distances = []
        predictions = [sum((c ^ ((x&m).bit_count()%2))<<x for x in range(8))
                       for c in range(2) for m in range(8)]
        for table in range(256):
            distances.append(min((table^p).bit_count() for p in predictions))
        self.assertEqual(sum(distances),352)

    def test_lookup_decoder_without_materializing_the_large_cube(self):
        from backdoor_tribes import learn_via_lookup
        from orbit_learner import Tree
        def mock(oracle, dim, size, tolerance):
            self.assertEqual(tolerance, Fraction(1,128))
            self.assertGreater(dim,2**32)
            return Tree(bit=dim-1, zero=Tree(), one=Tree(bit=0,zero=Tree(),one=Tree(label=1)))
        h = learn_via_lookup(lambda x:x&1,1,2,Fraction(1,4),mock)
        self.assertEqual([h(0),h(1)],[0,1])
