"""Bound lower-central factors by row reduction in a truncated F2-algebra."""
import argparse
from collections import Counter, deque
from itertools import chain, combinations


class TruncatedAlgebra:
    """Basis consists of words with no adjacent repeated letter."""

    def __init__(self, rank, degree):
        self.words = [()]
        level = [()]
        for _ in range(degree):
            level = [
                word + (letter,)
                for word in level
                for letter in range(rank)
                if not word or word[-1] != letter
            ]
            self.words.extend(level)
        self.index = {word: i for i, word in enumerate(self.words)}
        self.letters = [1 << self.index[(i,)] for i in range(rank)]
        self.degree = degree
        self.masks = [
            (1 << sum(len(word) <= i for word in self.words)) - 1
            for i in range(degree + 1)
        ]
        self.left = [
            [self.monomial((letter,), word) for word in self.words]
            for letter in range(rank)
        ]
        self.right = [
            [self.monomial(word, (letter,)) for word in self.words]
            for letter in range(rank)
        ]

    def monomial(self, left, right):
        if len(left) + len(right) > self.degree:
            return 0
        if left and right and left[-1] == right[0]:
            return 0
        return 1 << self.index[left + right]

    @staticmethod
    def positions(vector):
        while vector:
            bit = vector & -vector
            yield bit.bit_length() - 1
            vector ^= bit

    def mul(self, left, right, cap=None):
        if not left or not right:
            return 0
        if cap is None:
            cap = self.degree
        min_left = len(self.words[(left & -left).bit_length() - 1])
        min_right = len(self.words[(right & -right).bit_length() - 1])
        if min_left + min_right > cap:
            return 0
        left &= self.masks[cap - min_right]
        right &= self.masks[cap - min_left]
        value = 0
        left_positions = list(self.positions(left))
        right_positions = list(self.positions(right))
        for i in left_positions:
            u = self.words[i]
            for j in right_positions:
                v = self.words[j]
                if len(u) + len(v) > cap:
                    break
                value ^= self.monomial(u, v)
        return value

    def conjugate(self, x, letter):
        # If x = g - 1, return a_i g a_i - 1.
        return x ^ self.mul(letter, x) ^ self.mul(x, letter) ^ self.mul(
            letter, self.mul(x, letter)
        )

    def add_ideal_row(self, value, basis):
        pending = deque([value])
        while pending:
            row = pending.popleft()
            while row:
                pivot = (row & -row).bit_length() - 1
                if pivot in basis:
                    row ^= basis[pivot]
                    continue
                basis[pivot] = row
                support = list(self.positions(row))
                for multiplication in self.left + self.right:
                    multiple = 0
                    for i in support:
                        multiple ^= multiplication[i]
                    if multiple:
                        pending.append(multiple)
                break

    def quotient_dimensions(self, basis):
        remaining = Counter(
            len(word) for i, word in enumerate(self.words) if i not in basis
        )
        return [remaining[i] for i in range(self.degree + 1)]


def upper_dimensions(rank, degree, conjugation_depth):
    algebra = TruncatedAlgebra(rank, degree)
    # Each entry is g - 1 for a proved involution g. A new involution whose
    # least degree is > degree-3 cannot contribute a nonzero pair relator.
    eligible = algebra.masks[degree - 3]
    involutions = set(algebra.letters)
    frontier = involutions.copy()
    basis = {}
    for stage in range(conjugation_depth + 1):
        build_frontier = stage < conjugation_depth
        others = involutions - frontier
        earlier, current = sorted(others), sorted(frontier)
        pairs = chain(((x, y) for x in current for y in earlier),
                      combinations(current, 2))
        pair_count = len(current) * len(earlier) + len(current) * (len(current) - 1) // 2
        next_frontier = set()
        for x in sorted(frontier):
            algebra.add_ideal_row(algebra.mul(x, x), basis)
        for x, y in pairs:
            cap = degree if build_frontier else degree - 2
            xy = algebra.mul(x, y, cap)
            yx = algebra.mul(y, x, cap)
            algebra.add_ideal_row(algebra.mul(xy, xy) ^ algebra.mul(yx, yx), basis)
            if not build_frontier:
                continue
            # (gh)^2 - 1 for g = 1+x, h = 1+y and g^2 = h^2 = 1.
            square = xy ^ yx ^ algebra.mul(xy, x) ^ algebra.mul(yx, y)
            square ^= algebra.mul(xy, xy)
            if square & eligible:
                next_frontier.add(square)
        if build_frontier:
            for x in frontier:
                for letter in algebra.letters:
                    next_frontier.add(algebra.conjugate(x, letter))
        frontier = next_frontier - involutions
        involutions.update(frontier)
        print(stage, pair_count, algebra.quotient_dimensions(basis))
    return algebra.quotient_dimensions(basis)


def factor_dimensions(hilbert):
    """Extract exponents of (1+t^i) recursively from a Hilbert polynomial."""
    degree = len(hilbert) - 1
    product = [1] + [0] * degree
    factors = []
    for i in range(1, degree + 1):
        dimension = hilbert[i] - product[i]
        factors.append(dimension)
        for _ in range(dimension):
            for j in range(degree, i - 1, -1):
                product[j] += product[j - i]
    return factors


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rank", type=int, default=4)
    parser.add_argument("--degree", type=int, choices=(4, 5, 6, 7), default=5)
    parser.add_argument("--depth", type=int, default=1)
    args = parser.parse_args()
    print("stage, processed pairs, Hilbert dimensions")
    result = upper_dimensions(args.rank, args.degree, args.depth)
    print("formal exponents:", factor_dimensions(result))
