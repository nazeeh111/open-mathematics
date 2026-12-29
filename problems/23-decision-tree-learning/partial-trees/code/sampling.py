"""Uniform samples and deterministic coordinate selection for a terminal.

All assignments use low-bit-first integer masks. The same multiset works
after adaptive choices, since its guarantee quantifies over all subcubes.
"""
from collections import Counter
from fractions import Fraction
from functools import cache


def check(ok, text):
    if not ok:
        raise ValueError(text)


def log_up(x):
    x = Fraction(x)
    return ((x.numerator-1)//x.denominator).bit_length()


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


@cache
def modulus(degree):
    """First monic irreducible, by trial division through half the degree."""
    for p in range((1 << degree)+1, 2 << degree, 2):
        if all(remainder(p, q) for q in range(2, 2 << (degree//2))):
            return p
    raise ValueError('no irreducible polynomial')


def multiply(a, b, p):
    z = 0
    while b:
        if b & 1:
            z ^= a
        b >>= 1
        a <<= 1
    return remainder(z, p)


def biased_masks(n, degree):
    """Alon, Goldreich, Hastad and Peralta, binary dot products."""
    p = modulus(degree)
    for y in range(1 << degree):
        basis = []
        z = 1
        for _ in range(n):
            basis.append(z)
            z = multiply(z, y, p)
        for x in range(1 << degree):
            yield sum(((x & a).bit_count() & 1) << j for j, a in enumerate(basis))


class Words:
    def __init__(self, n, beta):
        check(n >= 0 and 0 < beta <= 1, 'sample parameters')
        self.n = n
        self.degree = max(1, log_up(n/Fraction(beta)))
        self.exact = n <= 2*self.degree

    def __iter__(self):
        if self.exact:
            yield from range(1 << self.n)
        else:
            yield from biased_masks(self.n, self.degree)

    def marginal(self, mask):
        if self.exact:
            z = mask
            while True:
                yield z, 1
                if z == 0:
                    break
                z = (z-1) & mask
        else:
            yield from Counter(x & mask for x in self).items()


def positions(mask):
    while mask:
        i = mask & -mask
        yield i
        mask ^= i


def project(mask, evaluate, samples, threshold, tolerance):
    """Return the retained mask, fixed ones outside it, and observed error.

    Tail words are chosen deterministically. Exact enumeration uses counts
    of both labels over the tails at each head, avoiding a quadratic scan.
    """
    check(0 < threshold < 1 and 0 < tolerance < 1, 'projection parameters')
    hist = dict(samples.marginal(mask))
    size = sum(hist.values())
    keys = {x: bool(evaluate(x)) for x in hist}

    def label(x):
        return keys[x] if x in keys else bool(evaluate(x))

    major = sum(i for i in positions(mask)
                if sum(t for x, t in hist.items() if keys[x] != label(x ^ i))
                >= threshold*size)
    if major == mask:
        return major, 0, Fraction(0)
    tail = mask ^ major
    count = Counter()
    for x, t in hist.items():
        count[x & major, keys[x]] += t
    if samples.exact:
        score = Counter()
        for x in hist:
            score[x & tail] += count[x & major, not keys[x]]
    else:
        score = {z: sum(t for (head, value), t in count.items() if label(head | z) != value)
                 for z in {x & tail for x in hist}}
    cost, z = min((weight, z) for z, weight in score.items())
    mismatch = Fraction(cost, size)
    check(mismatch <= tolerance, 'projection certificate')
    return major, z, mismatch
