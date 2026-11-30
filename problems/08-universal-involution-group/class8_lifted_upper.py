"""Bound the eighth lower central factor using involutions lifted from rank three."""

import argparse
from functools import cache
from itertools import permutations
from unittest.mock import patch

from first_residual_module import Group
from marked_closure_upper import TrackedAlgebra, remainder
import truncated_upper as upper


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree", type=int, choices=(8, 9), default=8)
    degree = parser.parse_args().degree
    algebra = TrackedAlgebra(4, degree)
    with patch.object(upper, "TruncatedAlgebra", return_value=algebra):
        upper.upper_dimensions(4, degree, 2)
    full_mask = algebra.masks[degree]
    prefix_mask = algebra.masks[degree - 3]

    @cache
    def prefix(word):
        if not word:
            return 0
        x, y = prefix(word[:-1]), algebra.letters[word[-1]]
        v = x ^ y ^ algebra.mul(x, y, degree - 3)
        return remainder(algebra, v & prefix_mask) & prefix_mask

    def relator(first, second):
        x, y = prefix(first), prefix(second)
        xy, yx = algebra.mul(x, y, degree - 2), algebra.mul(y, x, degree - 2)
        return remainder(
            algebra, (algebra.mul(xy, xy) ^ algebra.mul(yx, yx)) & full_mask
        )

    # The second word uses only markings 1, 2, 3. Identify them with the
    # three generators 0, 1, 2 of the exact rank-three model.
    first = (0,)
    second = tuple(map(int, "12123121323"))
    source = Group()
    value = 0
    for i in second:
        value = source.right_marks[i - 1][value]
    assert value and source.multiply(value, value) == 0

    total = 0
    for perm in permutations(range(4)):
        f = tuple(perm[i] for i in first)
        s = tuple(perm[i] for i in second)
        row = relator(f, s)
        assert row and not row & algebra.masks[7]
        algebra.add_ideal_row(row, algebra.basis)
        total += 1

    coefficients = algebra.quotient_dimensions(algebra.basis)
    print("Additional independent rows:", total)
    print("Upper Hilbert coefficients:", coefficients)
    print("Last factor upper bound:", upper.factor_dimensions(coefficients)[-1])


if __name__ == "__main__":
    main()
