"""Exact two-copy PPT and three-copy commuting-cycle tests for AME(8,6)."""

from fractions import Fraction
from itertools import product
from math import comb

N, D = 8, 6


def purity(size):
    return Fraction(1, D ** min(size, N - size))


def two_copy():
    plus_minus = [
        sum(
            (-1) ** j * comb(k, j) * comb(N - k, i) * purity(i + j)
            for j in range(k + 1)
            for i in range(N - k + 1)
        ) / 2**N
        for k in range(N + 1)
    ]
    # Inverse Walsh transform converts the normalized sector probabilities
    # into coefficients of tensor products of local identity and swap.
    coefficients = [
        sum(
            (-1) ** j * comb(k, j) * comb(N - k, i)
            * plus_minus[i + j]
            / ((D * (D + 1) // 2) ** (N - i - j)
               * (D * (D - 1) // 2) ** (i + j))
            for j in range(k + 1)
            for i in range(N - k + 1)
        ) / 2**N
        for k in range(N + 1)
    ]
    ppt = [
        sum(comb(k, j) * D**j * coefficients[j] for j in range(k + 1))
        for k in range(N + 1)
    ]
    assert min(plus_minus) >= 0 and min(ppt) >= 0
    assert sum(comb(N, k) * p for k, p in enumerate(plus_minus)) == 1
    assert sum(comb(N, k) * (D**2 - 1)**(N-k) * e
               for k, e in enumerate(ppt)) == 1
    return plus_minus, ppt


def three_copy():
    words = list(product(range(3), repeat=N))
    terms = []
    for word in words:
        largest = max(word.count(c) for c in range(3))
        terms.append((word, Fraction(1, D ** (2 * (N - largest)))
                      if largest >= 4 else None))

    lo, hi = Fraction(-1), Fraction(1)
    lo_sector = hi_sector = None
    for a in range(N + 1):
        for b in range(N - a + 1):
            sector = (a, b, N - a - b)
            eigenword = (0,) * a + (1,) * b + (2,) * sector[2]
            constant, slope = Fraction(0), 0
            for word, moment in terms:
                # Twice the real part of a cube root of unity.
                weight = 2 if sum(x*y for x, y in zip(word, eigenword)) % 3 == 0 else -1
                if moment is None:
                    slope += weight
                else:
                    constant += weight * moment
            if slope > 0 and -constant / slope > lo:
                lo, lo_sector = -constant / slope, sector
            elif slope < 0 and -constant / slope < hi:
                hi, hi_sector = -constant / slope, sector
            elif slope == 0:
                assert constant >= 0, sector
    assert lo <= hi
    return lo, hi, lo_sector, hi_sector


if __name__ == "__main__":
    for label, row in zip(("swap probabilities", "PPT eigenvalues"), two_copy()):
        print(label, *(str(x) for x in row))
    print("cycle moment interval and active sectors", *three_copy())
