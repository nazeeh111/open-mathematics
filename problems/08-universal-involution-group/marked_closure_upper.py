"""Test degree-eight marked-closure target vectors against genuine algebra relations."""

import argparse
from unittest.mock import patch

import truncated_upper as upper


class TrackedAlgebra(upper.TruncatedAlgebra):
    def quotient_dimensions(self, basis):
        self.basis = basis
        return super().quotient_dimensions(basis)


def pair_relator(algebra, x, y):
    xy = algebra.mul(x, y)
    yx = algebra.mul(y, x)
    return algebra.mul(xy, xy) ^ algebra.mul(yx, yx)


def remainder(algebra, vector):
    result = 0
    while vector:
        low = vector & -vector
        pivot = low.bit_length() - 1
        if pivot in algebra.basis:
            vector ^= algebra.basis[pivot]
        else:
            vector ^= low
            result |= low
    return result


def target_vectors(algebra):
    def bracket(x, y):
        return algebra.mul(x, y) ^ algebra.mul(y, x)

    a, b, c, d = algebra.letters
    spurs = [bracket(a, x) for x in (b, c, d)]
    p, q, r = [bracket(spurs[i], spurs[j]) for i, j in ((0, 1), (0, 2), (1, 2))]
    pq, pr, qr = bracket(p, q), bracket(p, r), bracket(q, r)
    return {"[C12,C13]": pq, "[C12,C23]": pr, "[C13,C23]": qr,
            "sum": pq ^ pr ^ qr}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--depth", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    algebra = TrackedAlgebra(4, 8)
    with patch.object(upper, "TruncatedAlgebra", return_value=algebra):
        upper.upper_dimensions(4, 8, args.depth)

    a, b, c, d = algebra.letters
    for conjugator in ((b, c), (b, d), (c, d), (b, c, d)):
        conjugate = a
        for letter in conjugator:
            conjugate = algebra.conjugate(conjugate, letter)
        algebra.add_ideal_row(pair_relator(algebra, a, conjugate), algebra.basis)

    for name, vector in target_vectors(algebra).items():
        print(f"{name} remainder terms: {remainder(algebra, vector).bit_count()}")


if __name__ == "__main__":
    main()
