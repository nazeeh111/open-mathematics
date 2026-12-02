"""Evaluate the elementary detector on all affine 2-elements."""
from collections import Counter
from oracle import Basis
from sylow import I, MUL, mul, rank_two, table


def trace(a):
    return a ^ MUL[a][a]


def correction(first, second):
    # Pair the first column of the first matrix with the second of the second.
    determinant = MUL[first & 3][second >> 6] ^ MUL[first >> 4 & 3][second >> 2 & 3]
    return trace(MUL[2][determinant])


def square(element, bit):
    v, h = element
    # The two copies of the central bit cancel.
    return mul(element, element), correction(v, table[h][v])


def main():
    identity = (0, I)
    counts = Counter()
    for q in Basis().group:
        q2, bit2 = square(q, 0)
        q4, bit4 = square(q2, bit2)
        if q4 != identity:
            continue
        assert bit4 == 0
        if q[1] == I and rank_two(q[0]):
            assert q2 == identity
            counts["good"] += 1
        elif q2 == identity:
            assert bit2 == 0
            counts["short_bad"] += 1
        else:
            counts["order_four_bad"] += 1
    assert square((I, I), 0) == (identity, 1)
    print("Good involutions:", counts["good"])
    print("Bad elements killed by two (including identity):", counts["short_bad"])
    print("Bad elements of order four:", counts["order_four_bad"])
    print("All fourth powers vanish; the chosen good square has central bit 1.")


if __name__ == "__main__":
    main()
