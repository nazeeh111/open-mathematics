"""Prime-field rank test for a two-coordinate F16 shear construction."""
from itertools import product
from shear_lift import multiply, square, rank

BASIS = tuple(1 << i for i in range(8))


def shear(parameter, vector):
    """Pairs of field elements use two nibbles in the existing F16 basis."""
    a, b = parameter & 15, parameter >> 4
    x, y = vector & 15, vector >> 4
    first = multiply(a, x) ^ multiply(b, y)
    second = multiply(multiply(2, square(b)), x) ^ multiply(square(a), y)
    return first | (second << 4)


def tensor_row(left, right):
    return sum(right << (8*i) for i in range(8) if left & (1 << i))


def main():
    # Bijectivity for every nonzero parameter and every nonzero input.
    assert all(len({shear(a, x) for x in range(256)}) == 256 for a in range(1, 256))
    assert all(len({shear(a, x) for a in range(256)}) == 256 for x in range(1, 256))
    triples = tuple(product(BASIS, repeat=3))
    correction_rank = rank(tensor_row(a, shear(b, x)) ^ tensor_row(b, shear(a, x))
                           for a, b, x in triples)
    bracket_rank = rank(tensor_row(shear(a, x), y) ^ tensor_row(shear(a, y), x)
                        for a, x, y in triples)
    assert (correction_rank, bracket_rank) == (64, 64)
    print("255 nonzero shears and evaluations bijective; ranks 64/64 and 64/64")


if __name__ == "__main__":
    main()
