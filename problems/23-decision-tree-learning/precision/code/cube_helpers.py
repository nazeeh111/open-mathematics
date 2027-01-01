"""Independent cube enumeration for the small examples in the paper."""
from functools import cache
from itertools import product


def majority(x):
    return x.bit_count() >= 3


def subsets(mask):
    value = mask
    while True:
        yield value
        if not value:
            return
        value = (value - 1) & mask


def bits(mask):
    while mask:
        i = mask & -mask
        yield i
        mask ^= i


@cache
def increasing(n):
    if not n:
        return (0, 1)
    return tuple(lo | (hi << (1 << (n-1)))
                 for lo, hi in product(increasing(n-1), repeat=2) if not lo & ~hi)


class PrimeCache:
    def __init__(self, n, ask):
        self.n, self.ask, self.queries, self.rows = n, ask, 0, []

    def __call__(self, x):
        for sign, mask in self.rows:
            if x & mask == sign*mask:
                return sign
        self.queries += 1
        sign = int(self.ask(x))
        row = x if sign else ((1 << self.n) - 1) ^ x
        z = x
        for i in bits(row):
            self.queries += 1
            if self.ask(z ^ i) == sign:
                z ^= i
                row ^= i
        self.rows.append((sign, row))
        return sign


def make_table(n, ask):
    return sum(int(ask(x)) << x for x in range(1 << n))


def predict(tree, x):
    while not isinstance(tree, int):
        i, lo, hi = tree
        tree = hi if x & i else lo
    return tree


def size(tree, used=0):
    if isinstance(tree, int):
        return 1
    i, lo, hi = tree
    assert not used & i
    return size(lo, used | i) + size(hi, used | i)
