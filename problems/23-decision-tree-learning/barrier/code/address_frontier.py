"""Section 7. A public embedding and decoder for arbitrary tree targets.

A bit vector is a nonnegative integer with coordinate zero at the low end.
The outer address comes first, followed by d independent selectors in
preorder. The leftmost complete subtree at index zero is replaced using a
contiguous interval of its vacated coordinates.
"""

from dataclasses import dataclass
from fractions import Fraction
from math import ceil

from reduction import Branch, evaluate


def select(x: int, first: int, t: int) -> int:
    """Evaluate the selector with t terminal signs, on 2t−1 private bits."""
    if t <= 0 or t & (t-1):
        raise ValueError("the terminal count must be a power of two")
    while t > 1:
        first += t if (x >> first) & 1 else 1
        t //= 2
    return (x >> first) & 1


@dataclass(frozen=True)
class Embedded:
    original: int
    d: int
    a: int = 2

    def __post_init__(self):
        if (self.original < 0 or self.d < max(4, self.original + 2)
                or self.d & (self.d-1) or self.a < 2):
            raise ValueError("invalid embedding parameters")

    @property
    def k(self):
        return self.d.bit_length() - 1

    @property
    def n(self):
        return self.d ** self.a

    @property
    def t(self):
        return self.n // (2*self.d)

    @property
    def start(self):
        # k address bits plus (a−2)k left edges in selector zero.
        return (self.a-1)*self.k

    @property
    def z(self):
        return self.start + self.original

    def query(self, f, x: int) -> int:
        if x < 0 or x.bit_length() > self.n:
            raise ValueError("point outside the enlarged cube")
        if x & ((1 << self.start)-1) == 0:
            original = (x >> self.start) & ((1 << self.original)-1)
            return f(original) ^ ((x >> self.z) & 1)
        i = x & (self.d-1)
        return select(x, self.k + i*(2*self.t-1), self.t)

    def restrict(self, tree, extra: int):
        """Freeze the entire prefix and the XOR bit to zero.

        All bits above the XOR coordinate are free auxiliary bits, even
        ones ignored by the target. The explicit stack handles long paths.
        """
        if extra < 0 or extra.bit_length() > self.n - self.z - 1:
            raise ValueError("wrong auxiliary assignment")
        pending = [(tree, False)]
        built = []
        while pending:
            node, join = pending.pop()
            if type(node) is int and node in (0, 1):
                built.append(node)
                continue
            if (not isinstance(node, Branch) or type(node.bit) is not int
                    or not 0 <= node.bit < self.n):
                raise ValueError("invalid tree")
            j = node.bit
            if join:
                right, left = built.pop(), built.pop()
                built.append(Branch(j - self.start, left, right))
            elif self.start <= j < self.z:
                pending.extend(((node, True), (node.one, False), (node.zero, False)))
            else:
                bit = j > self.z and ((extra >> (j - self.z - 1)) & 1)
                pending.append((node.one if bit else node.zero, False))
        return built[0]

    def exact(self, source):
        """Small check instances only. The reduction does not know source."""
        def translate(node):
            if isinstance(node, int):
                return Branch(self.z, node, 1-node)
            return Branch(self.start + node.bit, translate(node.zero), translate(node.one))

        def local(first, t):
            if first == self.start:
                return translate(source)
            if t == 1:
                return Branch(first, 0, 1)
            return Branch(first, local(first+1, t//2), local(first+t, t//2))

        def outer(i, bit):
            if bit == self.k:
                return local(self.k + i*(2*self.t - 1), self.t)
            return Branch(bit, outer(i, bit+1), outer(i + (1 << bit), bit+1))

        return outer(0, 0)


def reduce_learning(f, dimension: int, s: int, rho: Fraction, learn, getbits, a=2):
    """Call a hypothetical learner four times and choose by fresh validation.

    learn(oracle, n, s, eps, getbits) uses independent fair coins on each
    call and returns an ordinary Branch tree, or None on failure. The model
    requires explicit finite outputs and a polynomial running-time cap.
    """
    rho = Fraction(rho)
    if s < 1 or not 0 < rho <= 1:
        raise ValueError("invalid leaf or error bound")
    lower = max(4, dimension+2, 2*s, ceil(32/rho))
    e = Embedded(dimension, 1 << (lower-1).bit_length(), a)
    candidates = []
    for _ in range(4):
        trial = learn(lambda x: e.query(f, x), e.n, e.n, Fraction(1, e.n), getbits)
        try:
            candidates.append(e.restrict(trial, getbits(e.n-e.z-1)))
        except ValueError:
            candidates.append(0)
    errors = [0]*4
    for _ in range(ceil(39 / rho**2)):
        x = getbits(dimension)
        y = f(x)
        for i, trial in enumerate(candidates):
            errors[i] += evaluate(trial, x) != y
    return candidates[errors.index(min(errors))]
