"""Deterministic membership learning of increasing decision trees.

Words and sets of coordinates are integer masks. A tree is 0, 1, or
(one_bit_mask, low_tree, high_tree). Only learn needs an oracle.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from typing import Callable, NamedTuple


Tree = int | tuple[int, "Tree", "Tree"]
Face = tuple[int, int]  # (pinned positions, ones among the pins)


@dataclass(frozen=True)
class Parameters:
    D: int
    m: int
    L: int
    tau: Fraction


@dataclass(frozen=True)
class Result:
    tree: Tree
    leaves: int
    empirical_error: Fraction
    parameters: Parameters
    queries: int
    primes: int
    groups: tuple[int, ...]
    restrictions: int


def _ceil_log2(x):
    """Exact for rational x >= 1, also at powers of two."""
    return ((x.numerator - 1) // x.denominator).bit_length()


def parameters(s: int, r: int, epsilon: Fraction) -> Parameters:
    if any(type(z) is not int or z < 1 for z in (s, r)):
        raise ValueError("s and r must be positive integers")
    if not isinstance(epsilon, Fraction) or not 0 < epsilon < 1:
        raise ValueError("epsilon must be a Fraction strictly between 0 and 1")
    D = _ceil_log2(16 * s / epsilon)
    m = min(D, _ceil_log2(64 * r * D / epsilon))
    return Parameters(D, m, _ceil_log2(128 * D * D / epsilon),
                      epsilon / (32 * D))


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit
        mask ^= bit


class _Cache:
    """All discovered prime certificates, including long ones."""

    def __init__(self, n, oracle, s):
        self.full = (1 << n) - 1
        self.oracle = oracle
        self.s = s
        self.positive = []
        self.negative = []
        self.queries = 0

    def _ask(self, x):
        self.queries += 1
        label = self.oracle(x)
        if label not in (0, 1):
            raise ValueError("expected a Boolean label")
        return int(label)

    def lookup(self, x):
        for row in self.positive:
            if x & row == row:
                return 1
        for row in self.negative:
            if not x & row:
                return 0
        if len(self.positive) + len(self.negative) >= self.s:
            raise ValueError("more than s prime certificates required")
        label = self._ask(x)
        adverse = 0 if label else self.full
        row = x ^ adverse
        for bit in _bits(row):
            if self._ask((row ^ bit) ^ adverse) == label:
                row ^= bit
        (self.positive if label else self.negative).append(row)
        return label

    def groups(self, D):
        groups = {0}
        for pos in self.positive:
            if pos.bit_count() <= 2 * D:
                for neg in self.negative:
                    if neg.bit_count() <= 2 * D and (pos & neg).bit_count() == 1:
                        groups.add(pos | neg)
        return tuple(sorted(groups))


# Binary polynomials are masks of their nonzero coefficients.
def _rem(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def _mul(a, b, modulus):
    product = 0
    while b:
        if b & 1:
            product ^= a
        b >>= 1
        a <<= 1
    return _rem(product, modulus)


@lru_cache(maxsize=32)
def _modulus(u):
    """Reject any factor of degree j <= u/2 via gcd with X^(2^j) + X."""
    for p in range((1 << u) + 1, 2 << u, 2):
        power = 2  # X
        for _ in range(u // 2):
            power = _mul(power, power, p)
            a, b = p, power ^ 2
            while b:
                a, b = b, _rem(a, b)
            if a != 1:
                break
        else:
            return p
    raise ArithmeticError("no irreducible polynomial found")


def _degree(k, precision):
    # ceil(log2((k+1) * 2^precision)), including powers of two
    return precision + k.bit_length()


def _field_word(free, ones, modulus, a, b):
    """Read the low bits of b, ba, ba^2, ... into the free positions."""
    word = ones
    for bit in _bits(free):
        if b & 1:
            word |= bit
        b = _mul(b, a, modulus)
    return word


def _samples(free, ones, precision):
    """Stream completions with cylinder discrepancy at most 2^(-precision)."""
    k = free.bit_count()
    u = _degree(k, precision)
    if k < 2 * u or k == 0:
        subset = 0
        while True:
            yield ones | subset
            if subset == free:
                return
            subset = (subset - free) & free  # next submask in increasing order

    # Field of size q = 2^u. The low bit is a nonzero linear functional.
    modulus = _modulus(u)
    for a in range(1 << u):
        for b in range(1 << u):
            yield _field_word(free, ones, modulus, a, b)


class _Estimate(NamedTuple):
    positives: int
    exponent: int  # number of samples is 2^exponent
    visible: int   # directions passing the 3*tau/4 test


def _estimate(cache, face, tau, precision, flips):
    pins, ones = face
    free = cache.full ^ pins
    k = free.bit_count()
    exponent = min(k, 2 * _degree(k, precision))
    changes = dict.fromkeys(_bits(free), 0) if flips else {}
    positives = 0
    for x in _samples(free, ones, precision):
        label = cache.lookup(x)
        positives += label
        for bit in changes:
            changes[bit] += cache.lookup(x ^ bit) != label
    required = (3 * tau.numerator) << exponent
    visible = sum(bit for bit, count in changes.items()
                  if 4 * tau.denominator * count >= required)
    return _Estimate(positives, exponent, visible)


def _dictionary(cache, D, m, tau, precision):
    root = (0, 0)
    estimates = {root: _estimate(cache, root, tau, precision, True)}
    groups = cache.groups(D)  # Freeze before looking up any restricted samples.
    for group in groups:
        # Merge histories within this group. Only the signed pins and the
        # number of outside pins affect future extensions. An unpinned
        # group bit can take either value in the union over full patterns.
        seen = {root}
        todo = [root]
        while todo:
            face = todo.pop()
            pins, ones = face
            extend = pins.bit_count() < D
            if face not in estimates:
                estimates[face] = _estimate(cache, face, tau, precision, extend)
            if not extend:
                continue
            choices = group & ~pins
            if (pins & ~group).bit_count() < m:
                choices |= estimates[face].visible
            for bit in _bits(choices):
                for child in ((pins | bit, ones), (pins | bit, ones | bit)):
                    if child not in seen:
                        seen.add(child)
                        todo.append(child)
    return groups, estimates


class _Choice(NamedTuple):
    cost: int
    bit: int  # zero denotes a leaf, with its label in low
    low: int  # otherwise the child leaf counts
    high: int


def _expand(table, leaves):
    """Expand each occurrence separately, using an explicit postorder stack."""
    todo = [(0, 0, leaves)]
    out = []
    while todo:
        job = todo.pop()
        if isinstance(job, int):
            high = out.pop()
            low = out.pop()
            out.append((job, low, high))
            continue
        pins, ones, budget = job
        _, bit, low, high = table[pins, ones][budget]
        if bit:
            todo.append(bit)
            todo.append((pins | bit, ones | bit, high))
            todo.append((pins | bit, ones, low))
        else:
            out.append(low)
    return out[0]


def _optimize(full, estimates, s):
    """Minimize empirical error over the union dictionary, with at most s leaves."""
    # Weight each leaf by its exact fair probability before adding child costs.
    unit = max(pins.bit_count() + e.exponent for (pins, _), e in estimates.items())
    table = {}
    for face in sorted(estimates, key=lambda key: -key[0].bit_count()):
        pins, ones = face
        positives, exponent, _ = estimates[face]
        negatives = (1 << exponent) - positives
        cost = min(positives, negatives) << (unit - pins.bit_count() - exponent)
        candidates = {1: _Choice(cost, 0, int(positives > negatives), 0)}
        if cost and s > 1:
            for bit in _bits(full ^ pins):
                left = table.get((pins | bit, ones))
                right = table.get((pins | bit, ones | bit))
                if not left or not right:
                    continue
                # Both frontiers were inserted in increasing leaf count.
                for a, lo in left.items():
                    for b, hi in right.items():
                        size = a + b
                        if size > s:
                            break
                        err = lo.cost + hi.cost
                        if size not in candidates or err < candidates[size].cost:
                            candidates[size] = _Choice(err, bit, a, b)
        # A smaller tree of equal or lower cost works for every later budget.
        frontier = {}
        best = cost + 1
        for size in sorted(candidates):
            if candidates[size].cost < best:
                frontier[size] = candidates[size]
                best = frontier[size].cost
        table[face] = frontier
    root = table[0, 0]
    leaves = max(root)
    return _expand(table, leaves), leaves, Fraction(root[leaves].cost, 1 << unit)


def learn(n: int, oracle: Callable[[int], int], *,
          s: int, r: int, epsilon: Fraction) -> Result:
    """Learn under the increasing, s-leaf, read-r promise, with fair-bit error."""
    if type(n) is not int or n < 0:
        raise ValueError("n must be a nonnegative integer")
    p = parameters(s, r, epsilon)
    cache = _Cache(n, oracle, s)
    groups, estimates = _dictionary(cache, p.D, p.m, p.tau, 10 * p.D)
    tree, leaves, error = _optimize(cache.full, estimates, s)
    return Result(tree, leaves, error, p, cache.queries,
                  len(cache.positive) + len(cache.negative), groups, len(estimates))


def predict(tree: Tree, x: int) -> int:
    """Evaluate an explicit tree at word x."""
    while isinstance(tree, tuple):
        bit, low, high = tree
        tree = high if x & bit else low
    return tree
