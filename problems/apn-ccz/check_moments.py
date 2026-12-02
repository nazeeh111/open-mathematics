"""Replay the integer bounds and a finite-field control for the Moore moments."""
from itertools import permutations
from functools import reduce
from operator import xor


def check_weights():
    for m in range(5, 402, 2):
        q = 1 << m
        order = (q * q - 1) // 3
        for i in range(1, m - 2):
            exponent = q + q // 2 - 1 - (1 << i)
            assert exponent.bit_count() == m - 1
            assert (order + exponent).bit_count() == m - (2 if i % 2 else 3)
        assert q // 2 - 1 > (q + 1) // 3
        if m >= 7:
            assert max(3 * (q // 8 - 1), q // 4 + 5) < q // 2 - 1
            assert ((q - 2) // 3).bit_count() == (m - 1) // 2
            assert 2 ** ((m - 3) // 2) > 2


def multiply(a, b):
    product = 0
    while b:
        if b & 1:
            product ^= a
        a <<= 1
        if a & 1024:
            a ^= 0x409
        b >>= 1
    return product


def power(x, e):
    result = 1
    while e:
        if e & 1:
            result = multiply(result, x)
        x = multiply(x, x)
        e >>= 1
    return result


def check_field():
    # A complete multiplicative cycle certifies the chosen field representation.
    assert {power(2, i) for i in range(1023)} == set(range(1, 1024))
    seen_nonzero = False
    for basis, cube_space in [([power(2, 33*j) for j in range(4)], True),
                              ([1, 2, 4, 8], False)]:
        span = [0]
        for v in basis:
            span += [x ^ v for x in span]
        assert len(set(span)) == 16
        if cube_space:
            assert all(power(x, 341) == 1 for x in span[1:])
        for i in [1, 2]:
            rows = [0, 1, 2, 3]
            rows[i] = 5
            determinant = 0
            for perm in permutations(basis):
                term = 1
                for j, v in zip(rows, perm):
                    term = multiply(term, power(v, 1 << j))
                determinant ^= term
            e = 47 - (1 << i)
            assert determinant == reduce(xor, (power(x, e) for x in span))
            assert reduce(xor, (power(x, e + 341) for x in span)) == 0
            if cube_space:
                assert determinant == 0
            else:
                seen_nonzero |= bool(determinant)
    assert seen_nonzero


if __name__ == '__main__':
    check_weights()
    check_field()
    print("Passed: odd m from 5 through 401; Moore moments on cube and mixed controls in GF(1024).")
