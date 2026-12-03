"""Exact-support test for six bits plus a nine-dimensional logical ancilla."""
from fractions import Fraction
from math import comb


def coefficient():
    # If k bits and the ancilla are mixed, this is the purity multiplied
    # by their joint dimension. For k>4 use the complementary flat cut.
    scaled = []
    for k in range(7):
        purity = (Fraction(1,9*2**k) if k <= 4 else
                  Fraction(1,36*2**(6-k)))
        scaled.append(9*2**k*purity)
    return sum((-1)**(6-k)*comb(6,k)*v for k,v in enumerate(scaled))


if __name__ == '__main__':
    assert coefficient() == -3
    print('Required squared correlation sum:', coefficient())
