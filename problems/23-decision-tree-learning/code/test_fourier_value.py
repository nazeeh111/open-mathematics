from fractions import Fraction as F
from itertools import combinations, product
from random import Random
import unittest

from fourier_value import estimate_value, exact_walsh, soft_value


def bent(x, complete):
    pairs = combinations(range(4), 2) if complete else ((0,1),(2,3))
    quadratic = sum(((x >> i) & 1) * ((x >> j) & 1) for i,j in pairs)
    return (-1)**quadratic


def restricted_lift(width, pins, complete):
    free = [i for i in range(4*width) if i not in pins]
    fixed = sum(v << i for i,v in pins.items())
    table = []
    for assignment in range(1 << len(free)):
        raw = fixed | sum(((assignment >> j) & 1) << i for j,i in enumerate(free))
        logical = 0
        for i in range(4):
            word = (raw >> (i*width)) & ((1 << width)-1)
            logical |= (word.bit_count() % 2) << i
        table.append(bent(logical,complete))
    return table


class FourierValues(unittest.TestCase):
    def test_soft_threshold_objective(self):
        for penalty in (F(1,8), F(1,4), F(3,4), F(5,4)):
            for complete in (True,False):
                truth = [bent(x,complete) for x in range(16)]
                walsh = exact_walsh(truth)
                fitted = [max(v-penalty,0)-max(-v-penalty,0) for v in walsh]
                primal = sum((v-p)**2 for v,p in zip(walsh,fitted))
                primal += 2*penalty*sum(map(abs,fitted))
                self.assertEqual(soft_value(walsh,penalty),primal)
                self.assertEqual(estimate_value(4,truth.__getitem__,penalty,
                                                F(1,16),F(1,8)),primal)

    def test_sign_sampling(self):
        # A parity has one coefficient of absolute magnitude one. Both stages
        # use the seeded MQ sampler; a parity coefficient estimate is exact.
        oracle = lambda x: -((-1)**((x & 5).bit_count()%2))
        penalty = F(9,10)
        value = estimate_value(3,oracle,penalty,F(1,2),F(1,8),Random(46),
                               enumerate_small=False)
        self.assertEqual(value, 1-(1-penalty)**2)

    def test_bent_pair_with_parity_blocks_and_pins(self):
        for width in (1,2):
            for count in range(width):
                for positions in combinations(range(4*width), count):
                    for values in product(range(2), repeat=count):
                        pins = dict(zip(positions,values))
                        spectra = [exact_walsh(restricted_lift(width,pins,choice))
                                   for choice in (False,True)]
                        self.assertEqual(tuple(map(abs,spectra[0])), tuple(map(abs,spectra[1])))
                        self.assertEqual(sum(bool(c) for c in spectra[0]),16)
                        self.assertEqual({abs(c) for c in spectra[0] if c},{F(1,4)})
