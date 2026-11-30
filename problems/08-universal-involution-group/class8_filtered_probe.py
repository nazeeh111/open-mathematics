"""Probe the marked unit subgroup of the filtered upper algebra in class eight."""

import argparse
from random import Random
from unittest.mock import patch

from marked_closure_upper import TrackedAlgebra, remainder
import truncated_upper as upper


def bracket_dimensions(algebra):
    representatives = algebra.letters
    dimensions = [len(representatives)]
    for degree in range(2, 9):
        mask = algebra.masks[degree] ^ algebra.masks[degree - 1]
        rows = {
            pivot: row & mask
            for pivot, row in algebra.basis.items()
            if (1 << pivot) & mask
        }
        inherited = set(rows)
        for x in representatives:
            for y in algebra.letters:
                vector = algebra.mul(x, y, degree) ^ algebra.mul(y, x, degree)
                while vector:
                    pivot = (vector & -vector).bit_length() - 1
                    if pivot not in rows:
                        rows[pivot] = vector
                        break
                    vector ^= rows[pivot]
        representatives = [row for pivot, row in rows.items() if pivot not in inherited]
        dimensions.append(len(representatives))
    return dimensions


def random_conjugate(algebra, random):
    letter = random.randrange(4)
    conjugator = tuple(random.randrange(4) for _ in range(8))
    unit = algebra.letters[letter]
    for step in conjugator:
        unit = remainder(algebra, algebra.conjugate(unit, algebra.letters[step]))
    return unit, (letter, conjugator)


def probe_pairs(algebra, samples):
    random = Random(0)
    for _ in range(samples):
        x, first = random_conjugate(algebra, random)
        y, second = random_conjugate(algebra, random)
        assert not remainder(algebra, algebra.mul(x, x))
        assert not remainder(algebra, algebra.mul(y, y))
        xy = algebra.mul(x, y, 6)
        yx = algebra.mul(y, x, 6)
        relator = algebra.mul(xy, xy) ^ algebra.mul(yx, yx)
        residual = remainder(algebra, relator)
        if residual:
            print("Inadmissible pair of conjugates:", first, second)
            print("Nonzero remainder support:", residual.bit_count())
            return
    print(f"Sampled conjugate pairs satisfying the relation: {samples}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--samples", type=int, default=0)
    args = parser.parse_args()
    algebra = TrackedAlgebra(4, 8)
    with patch.object(upper, "TruncatedAlgebra", return_value=algebra):
        upper.upper_dimensions(4, 8, 2)
    print("Generated bracket span dimensions:", bracket_dimensions(algebra))
    if args.samples:
        probe_pairs(algebra, args.samples)


if __name__ == "__main__":
    main()
