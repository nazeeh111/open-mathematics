"""Exact site-averaged two-copy test for the rank-six ternary code."""
from fractions import Fraction as F
from itertools import product
from math import comb
from trit_six import logical_supports


def moments():
    # Mean sums of squared Pauli expectations on supports contained in k bits,
    # separately for the identity and each nonidentity logical Weyl label.
    u = [F(1)] * 9
    v = [F(0), F(0), F(0), F(1, 64), F(1, 10)] + [F(0)] * 4
    for k in range(5, 9):
        scale = F(2**(2*k-8), 9)
        u[k] = scale * (u[8-k] + 80*v[8-k])
        v[k] = scale * (u[8-k] - v[8-k])
    return u, v


def exact_support(seq, k):
    return sum((-1)**(k-j)*comb(k, j)*seq[j] for j in range(k+1))


def local_coefficients(n, minus, dim, ppt):
    # Coefficient of x^s when the term for each site swaps on x.
    positive = (dim, -1) if ppt else (1, 1)
    negative = (0, dim**2-1) if ppt else (1, -1)
    poly = [1]
    for a, b in [positive]*(n-minus) + [negative]*minus:
        poly = [a*x+b*y for x, y in zip(poly+[0], [0]+poly)]
    return poly


def main():
    u, v = moments()
    p = [[(u[k]+(9**j-1)*v[k])/(3**j*2**k) for k in range(9)] for j in range(3)]
    assert p[0] == [F(1), F(1, 2), F(1, 4), F(1, 8), F(1, 16),
                    F(1, 32), F(1, 36), F(1, 18), F(1, 9)]
    for j, k in product(range(3), range(9)):
        assert p[j][k] == p[2-j][8-k]
    supports = logical_supports()
    for label, masks in supports.items():
        seq = v if any(label) else u
        for k in range(9):
            mass = exact_support(seq, k)
            assert mass >= 0
            if mass and (any(label) or k):
                assert any(t.bit_count() == k and all((r|t).bit_count() > 4 for r in masks)
                           for t in range(256))
    for ppt, h, t in product((False, True), range(3), range(9)):
        left = local_coefficients(2, h, 3, ppt)
        right = local_coefficients(8, t, 2, ppt)
        value = sum(left[j]*right[k]*p[j][k] for j,k in product(range(3), range(9)))
        assert value >= 0
        if not ppt and (h+t)%2:
            assert value == 0
    print("81 logical labels, 9 support sizes, 27 complementary purities, 54 swap/PPT sectors verified")


if __name__ == '__main__':
    main()
