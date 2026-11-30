"""Independently multiply the positive factorizations in each free-product factor."""

from itertools import product
from math import gcd
import unittest


def inverse(word):
    return tuple(-letter for letter in reversed(word))


def commutator(u, v):
    return u + v + inverse(u) + inverse(v)


def normal_form(word, modulus):
    """Reduced syllables in C_m * C_m, with letters ±1 and ±2."""
    syllables = []
    for letter in word:
        axis = abs(letter)
        exponent = 1 if letter > 0 else -1
        if syllables and syllables[-1][0] == axis:
            exponent += syllables.pop()[1]
        if exponent % modulus:
            syllables.append((axis, exponent % modulus))
    return syllables


def factor_conjugators(modulus, A, B, count):
    r, s = A % modulus, B % modulus
    x, y = (1,), (2,)
    shift = ()
    if r * s > (modulus - r) * (modulus - s):
        r, s = modulus - r, modulus - s
        shift = inverse(x + y)
        x, y = inverse(x), inverse(y)
    if count < r * s or (count - r * s) % modulus:
        raise ValueError("impossible positive factor count")
    for i in reversed(range(r)):
        for j in range(s):
            yield x * i + y * j + shift
    for _ in range((count - r * s) // modulus):
        for i in reversed(range(modulus)):
            yield (1,) * i


class TileGroupTests(unittest.TestCase):
    def check_factor(self, m, A, B, k):
        c = commutator((1,), (2,))
        factors = list(factor_conjugators(m, A, B, k))
        self.assertEqual(len(factors), k)
        word = tuple(letter for g in factors for letter in g + c + inverse(g))
        target = commutator((1,) * (A % m), (2,) * (B % m))
        self.assertEqual(normal_form(word, m), normal_form(target, m))

    def test_high_low_and_padding(self):
        for m in range(1, 8):
            for r, s in product(range(m), repeat=2):
                minimum = min(r * s, (m-r) * (m-s))
                for extra in (0,m,2*m):
                    self.check_factor(m, r+m, s+2*m, minimum+extra)

    def test_joint_counts(self):
        for a,b in ((2,3),(3,4),(1,5),(4,5)):
            self.assertEqual(gcd(a,b), 1)
            for A,B in product(range(1,10), repeat=2):
                lower = max(min((A%m)*(B%m),(m-A%m)*(m-B%m)) for m in (a,b))
                k = lower + (A*B-lower) % (a*b)
                for m in (a,b):
                    self.check_factor(m,A,B,k)

    def test_integer_no_instance_passes(self):
        for m in (4,5):
            self.check_factor(m,22,32,4)


if __name__ == "__main__":
    unittest.main()
