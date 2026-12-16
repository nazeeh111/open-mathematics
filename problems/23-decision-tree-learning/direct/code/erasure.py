"""Small executable instances of the binary erasure construction.

All positions start at zero. A coordinate of a linear map on m bits
is stored as the integer mask of a binary linear form, low bit first.
The reduction can publish the generator without exposing any message.
"""
from dataclasses import dataclass
from functools import lru_cache, reduce
from itertools import product
from math import isqrt
from operator import xor


def parity(x):
    return x.bit_count() & 1


def evaluate(forms, word):
    return sum(parity(row & word) << i for i, row in enumerate(forms))


def combine(forms, subset):
    return reduce(xor, (forms[i] for i in subset), 0)


def consistent(equations):
    """Binary equations (linear mask, right hand bit) admit one common solution."""
    basis = {}
    for row, value in equations:
        while row:
            j = row.bit_length() - 1
            if j not in basis:
                basis[j] = row, value
                break
            a, b = basis[j]
            row, value = row ^ a, value ^ b
        if not row and value:
            return False
    return True


def spanning_subset(forms, indices, target):
    """Return a set of indices whose forms XOR to target, or None."""
    basis = {}
    for i in indices:
        row, subset = forms[i], {i}
        while row:
            j = row.bit_length() - 1
            if j not in basis:
                basis[j] = row, subset
                break
            a, b = basis[j]
            row, subset = row ^ a, subset ^ b
    result = set()
    while target:
        j = target.bit_length() - 1
        if j not in basis:
            return None
        a, b = basis[j]
        target, result = target ^ a, result ^ b
    return tuple(sorted(result))


def remainder(a, modulus):
    while a.bit_length() >= modulus.bit_length():
        a ^= modulus << (a.bit_length() - modulus.bit_length())
    return a


@lru_cache(maxsize=None)
def modulus_for(bits):
    """First monic irreducible, by trial division over F_2."""
    if bits < 1:
        raise ValueError("positive field degree required")
    for poly in range(1 << bits, 2 << bits):
        if all(remainder(poly, d) for d in range(2, 2 << (bits // 2))):
            return poly
    raise ArithmeticError("no irreducible")


@dataclass(frozen=True)
class Field:
    bits: int

    @property
    def size(self):
        return 1 << self.bits

    def mul(self, a, b):
        p = 0
        while b:
            if b & 1:
                p ^= a
            a <<= 1
            b >>= 1
        return remainder(p, modulus_for(self.bits))

    def inv(self, a):
        if not a:
            raise ZeroDivisionError()
        return next(b for b in range(1, self.size) if self.mul(a, b) == 1)

    def lagrange(self, side, i, point):
        top = bottom = 1
        for j in range(side):
            if i != j:
                top = self.mul(top, point ^ j)
                bottom = self.mul(bottom, i ^ j)
        return self.mul(top, self.inv(bottom))


@lru_cache(maxsize=None)
def inner(bits):
    """Greedy code construction with a distance strictly above s/8.

    The odd stride permutes all candidate words. It avoids starting with
    an exponential run of low-weight candidates in finite replays.
    """
    s = 1 << (16 * bits - 1).bit_length()
    stride = isqrt(2 << (2*s)) | 1
    span, rows = [0], []
    for _ in range(bits):
        candidates = ((i*stride) % (1 << s) for i in range(1 << s))
        x = next(y for y in candidates
                 if all((z ^ y).bit_count() > s // 8 for z in span))
        rows.append(x)
        span += [z ^ x for z in span]
    return tuple(sum(((x >> i) & 1) << j for j, x in enumerate(rows))
                 for i in range(s))


def grid_index(point, base):
    out = 0
    for x in point:
        out = out * base + x
    return out


@dataclass(frozen=True)
class Grid:
    bits: int
    dimension: int
    side: int
    message_bits: int

    def __post_init__(self):
        if min(self.bits, self.dimension, self.side, self.message_bits) < 1:
            raise ValueError("positive parameters required")
        if self.message_bits > self.bits * self.side ** self.dimension:
            raise ValueError("message does not fit on grid")
        if self.side > 1 << self.bits or self.degree >= (1 << self.bits) - 1:
            raise ValueError("line degree too large")

    @property
    def degree(self):
        return self.dimension * (self.side - 1)

    @property
    def length(self):
        return len(inner(self.bits)) * (1 << (self.bits * self.dimension))

    def generator(self):
        """Interpolate the unit messages on the Cartesian grid."""
        field = Field(self.bits)
        grid = tuple(product(range(self.side), repeat=self.dimension))
        enc = inner(self.bits)
        weights = {(i, a): field.lagrange(self.side, i, a)
                   for a in range(field.size) for i in range(self.side)}
        rows = []
        for point in product(range(field.size), repeat=self.dimension):
            images = []
            for data in grid:
                c = 1
                for i, a in zip(data, point):
                    c = field.mul(c, weights[i, a])
                for j in range(self.bits):
                    images.append(field.mul(c, 1 << j))
            for linear in enc:
                rows.append(sum(parity(linear & z) << i
                                for i, z in enumerate(images[:self.message_bits])))
        return tuple(rows)

    def repair(self, forms, erased, variable):
        """Find a reconstruction along one line. No message values are used."""
        if variable not in range(self.message_bits) or len(forms) != self.length:
            raise ValueError("wrong dimension")
        field, width = Field(self.bits), len(inner(self.bits))
        systematic = tuple(product(range(self.side), repeat=self.dimension))
        target = systematic[variable // self.bits]
        erased = frozenset(erased)
        if any(i not in range(self.length) for i in erased):
            raise ValueError("invalid erasures")
        for direction in product(range(field.size), repeat=self.dimension):
            if not any(direction):
                continue
            keep = []
            for t in range(1, field.size):
                pt = tuple(x ^ field.mul(t, d) for x, d in zip(target, direction))
                base = width * grid_index(pt, field.size)
                live = [i for i in range(base, base + width) if i not in erased]
                if len(live) > width - width // 8:
                    keep.extend(live)
                if len(keep) >= width * self.degree + 1:
                    result = spanning_subset(forms, keep, 1 << variable)
                    if result is not None:
                        return result
        raise ValueError("unrecoverable with these parameters and erasures")
