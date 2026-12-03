from itertools import product
import random
import unittest
from xor_blocks import recover

def unpack(result,x):
    bit,factors=result
    for coords,table in factors:
        bit ^= table[sum(((x>>i)&1)<<j for j,i in enumerate(coords))]
    return bit

class Recovery(unittest.TestCase):
    def test_all_pairs(self):
        for p,q in product(range(16),repeat=2):
            f=lambda x: ((p>>(x&3))^(q>>(x>>2)))&1
            result=recover(f,4,2)
            self.assertTrue(all(unpack(result,x)==f(x) for x in range(16)))
    def test_corruption_and_scrambled_blocks(self):
        g=lambda x: 1^((x&1)&(x>>4))%2^(((x>>1)&(x>>5))%2)
        f=lambda x: g(x)^int(x==93)
        result=recover(f,7,2,rng=random.Random(23),exact_small=False)
        self.assertTrue(all(unpack(result,x)==g(x) for x in range(128)))
    def test_oversized(self):
        self.assertIsNone(recover(lambda x:int(x==7),3,2))

    def test_compiler_and_learner(self):
        from xor_blocks import compile_factors, learn
        for p,q in product(range(16),repeat=2):
            factors=[((0,2),tuple((p>>z)&1 for z in range(4))),
                     ((1,3),tuple((q>>z)&1 for z in range(4)))]
            h=compile_factors(1,factors,16,0.25)
            self.assertTrue(all(h(x)==unpack((1,factors),x) for x in range(16)))
        h=learn(lambda x:int((x&3)==3)^(x>>3&1),4,2,8,0.25)
        self.assertTrue(all(h(x)==(int((x&3)==3)^(x>>3&1)) for x in range(16)))
