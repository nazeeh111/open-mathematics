"""Address masks and inverse restrictions for ordinary decision trees."""

from dataclasses import dataclass
from fractions import Fraction
import math
import random

from orbit_learner import Tree


def xor_columns(columns, bits):
    """Apply a binary matrix represented by its column masks."""
    result = 0
    while bits:
        lowest = bits & -bits
        result ^= columns[lowest.bit_length() - 1]
        bits ^= lowest
    return result


def independent_columns(columns):
    """Return a basis of the span of the supplied column masks."""
    pivots = {}
    for column in columns:
        while column and column.bit_length() in pivots:
            column ^= pivots[column.bit_length()]
        if column:
            pivots[column.bit_length()] = column
    return tuple(pivots.values())


@dataclass(frozen=True)
class AddressMatrix:
    dimension: int
    columns: tuple

    def __post_init__(self):
        if self.dimension <= 0 or len(set(self.columns)) != len(self.columns):
            raise ValueError("dimension must be positive and columns distinct")
        if any(not 0 < column < 1 << self.dimension for column in self.columns):
            raise ValueError("every column must be nonzero and fit the dimension")

    def address(self, raw):
        return xor_columns(self.columns, raw)

    def minimum_row_weight(self):
        """Minimum weight over all nonzero linear combinations of rows."""
        return min(
            sum((dual & column).bit_count() & 1 for column in self.columns)
            for dual in range(1, 1 << self.dimension)
        )

    def rank_after_deleting(self, deleted):
        return len(independent_columns(
            column for index, column in enumerate(self.columns) if index not in deleted
        ))

    def conditional_address_law(self, fixed):
        """Exact address law conditional on the given raw bit assignments."""
        if any(not 0 <= i < len(self.columns) or value not in (0, 1)
               for i, value in fixed.items()):
            raise ValueError("invalid raw address restriction")
        offset = self.address(sum(1 << i for i, value in fixed.items() if value))
        basis = independent_columns(
            column for index, column in enumerate(self.columns) if index not in fixed
        )
        support = [offset]
        for column in basis:
            support += [value ^ column for value in support]
        return dict.fromkeys(support, Fraction(1, len(support)))


def verified_matrix(dimension, length, fixed_budget, rng=None, attempts=16):
    """Sample distinct columns and check minimum row weight > fixed_budget+2."""
    if dimension < 1 or not 1 <= length < 1 << dimension or fixed_budget < 0:
        raise ValueError("invalid address matrix dimensions or deletion budget")
    if attempts < 1 or length < dimension + fixed_budget + 2:
        raise ValueError("rank guarantee impossible for these parameters")
    rng = random.Random() if rng is None else rng
    for _ in range(attempts):
        matrix = AddressMatrix(dimension, tuple(rng.sample(range(1, 1 << dimension), length)))
        if matrix.minimum_row_weight() > fixed_budget + 2:
            return matrix
    raise ValueError("no verified address matrix found within attempt budget")


@dataclass(frozen=True)
class InverseRestriction:
    raw_a: int
    raw_b: int
    dummy: int


@dataclass(frozen=True)
class AddressMask:
    n: int
    matrix: AddressMatrix

    def __post_init__(self):
        if not 0 <= self.n <= self.data_width:
            raise ValueError("n exceeds the number of data coordinates")

    @property
    def data_width(self):
        return 1 << self.matrix.dimension

    @property
    def raw_width(self):
        return len(self.matrix.columns)

    @property
    def width(self):
        return self.data_width + 2 * self.raw_width

    def split(self, point):
        data = point & ((1 << self.data_width) - 1)
        raw_a = (point >> self.data_width) & ((1 << self.raw_width) - 1)
        raw_b = point >> (self.data_width + self.raw_width)
        return data, raw_a, raw_b

    def oracle(self, original):
        """Return the masked oracle on data first, then raw block A, then B."""
        def masked(point):
            data, raw_a, raw_b = self.split(point)
            first, second = self.matrix.address(raw_a), self.matrix.address(raw_b)
            sign = 1 - 2 * (((data >> first) ^ (data >> second)) & 1)
            return original(data & ((1 << self.n) - 1)) * sign
        return masked

    def lift(self, point, restriction):
        return (
            point | (restriction.dummy << self.n)
            | (restriction.raw_a << self.data_width)
            | (restriction.raw_b << (self.data_width + self.raw_width))
        )

    def sample_restriction(self, rng=None):
        rng = random.Random() if rng is None else rng
        return InverseRestriction(
            rng.getrandbits(self.raw_width), rng.getrandbits(self.raw_width),
            rng.getrandbits(self.data_width - self.n),
        )

    def decode(self, tree, restriction):
        """Fix raw/dummy bits, cancel the mask, and use at most four times the leaves."""
        a, b = self.matrix.address(restriction.raw_a), self.matrix.address(restriction.raw_b)
        fixed_point = self.lift(0, restriction)
        selected = () if a == b else (a, b)
        extra = tuple(bit for bit in selected if bit < self.n)
        negative = sum(fixed_point >> bit & 1 for bit in selected if bit >= self.n) & 1

        def restrict(node, assignments, negate):
            if node.bit < 0:
                return Tree(label=-node.label if negate else node.label)
            if node.bit in assignments or node.bit >= self.n:
                value = assignments.get(node.bit, fixed_point >> node.bit & 1)
                return restrict(node.one if value else node.zero, assignments, negate)
            return Tree(bit=node.bit,
                        zero=restrict(node.zero, assignments, negate),
                        one=restrict(node.one, assignments, negate))

        def unmask(index, assignments, negate):
            if index == len(extra):
                return restrict(tree, assignments, negate)
            bit = extra[index]
            return Tree(bit=bit, zero=unmask(index + 1, {**assignments, bit: 0}, negate),
                        one=unmask(index + 1, {**assignments, bit: 1}, negate ^ 1))

        return unmask(0, {}, negative)

def recover_with_learner(mask, original, size, epsilon, promised_learner, rng=None):
    """Run the reduction with a supplied mask and independent promised learner runs.

    The theorem requires a mask meeting its matrix and dimension conditions.
    promised_learner(width, oracle, budget, error) must return an ordinary Tree.
    Use fresh internal randomness for each invocation of a randomized learner.
    """
    if size < 1 or not 0 < epsilon <= 1:
        raise ValueError("invalid size or accuracy")
    rng = random.Random() if rng is None else rng
    budget = 4 * (1 << (2 * mask.raw_width)) * size
    query = mask.oracle(original)
    candidates = []
    for _ in range(4):
        tree = promised_learner(mask.width, query, budget, epsilon / 16)
        candidates.append(mask.decode(tree, mask.sample_restriction(rng)))

    error_counts = [0] * len(candidates)
    for _ in range(math.ceil(8 * math.log(128) / epsilon**2)):
        point = rng.getrandbits(mask.n)
        label = original(point)
        for i, candidate in enumerate(candidates):
            error_counts[i] += candidate(point) != label
    return candidates[min(range(len(candidates)), key=error_counts.__getitem__)]
