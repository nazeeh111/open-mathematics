"""Finite phase identity and an interval trace-test certificate on a ququart triple."""
from itertools import permutations, product

from check_hollow_sections import Q, conjugate, csum, exact_case, interval, mul


def phase_average():
    # Frequencies of conjugate(x_j) x_k on the cube-root phase grid.
    # Fix the first coordinate's phase. All 12 off-diagonal characters
    # must be nonconstant and mutually orthogonal to recover the variance.
    phases = [(0,) + tail for tail in product(range(3), repeat=3)]
    chars = [[(v[k] - v[j]) % 3 for v in phases]
             for j, k in permutations(range(4), 2)]
    for index, char in enumerate(chars):
        for other in [[0] * len(phases)] + chars[:index]:
            differences = [(a - b) % 3 for a, b in zip(char, other)]
            assert [differences.count(i) for i in range(3)] == [9, 9, 9]


def real_frame():
    gates = exact_case((-3, 1, -1, -2), (4, 4, -4, 3), Q(51164507, 107033232))
    # Images of the unit vector (1,1,1,1)/2. The first two are orthogonal.
    images = [[tuple(v * Q(1, 2) for v in csum(row)) for row in gate] for gate in gates]
    def inner(left, right):
        return csum(mul(conjugate(x), y) for x, y in zip(left, right))
    overlaps = [inner(images[i], images[j]) for i, j in ((0, 1), (1, 2), (2, 0))]
    # det = 1 - S + 2 Re(g01 g12 g20), and tr adj = 3 - S.
    squared = sum((mul(z, conjugate(z))[0] for z in overlaps), interval(0))
    triple = mul(mul(overlaps[0], overlaps[1]), overlaps[2])[0]
    determinant = interval(1) - squared + 2 * triple
    numerator = interval(3) - squared
    assert determinant.lo > 0
    assert (numerator - Q(3679, 1000) * determinant).lo > 0
    assert (Q(3680, 1000) * determinant - numerator).lo > 0


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('verification requires assertions')
    phase_average()
    real_frame()
    print('27-ray phase identity verified. Fixture inverse trace is between 3.679 and 3.680.')
