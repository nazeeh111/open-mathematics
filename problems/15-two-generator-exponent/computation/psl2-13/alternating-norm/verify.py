"""Check the nonzero norm of the determinant on a six-dimensional Jordan quotient."""

from itertools import permutations
from math import comb, factorial

P = 13


def determinant(matrix):
    total = 0
    for perm in permutations(range(len(matrix))):
        sign = (-1) ** sum(a > b for i, a in enumerate(perm) for b in perm[i + 1 :])
        product = sign
        for row, column in enumerate(perm):
            product *= matrix[row][column]
        total += product
    return total % P


def columns():
    """Iterate the first three columns of the powers of a unit lower Jordan matrix."""
    power = [[int(row == col) for col in range(3)] for row in range(6)]
    partial = [[0] * 3 for _ in range(6)]
    for _ in range(P):
        yield [row[:] for row in partial]
        for row, addend in zip(partial, power):
            for col in range(3):
                row[col] = (row[col] + addend[col]) % P
        for row in range(5, 0, -1):
            for col in range(3):
                power[row][col] = (power[row][col] + power[row - 1][col]) % P


def main():
    # The first three argument slots are fixed at e0, e1, e2.
    # In the remaining slots use shifts e0, e1, e2 and X=0.
    direct = sum(determinant([[-x for x in row] for row in s[3:]])
                 for s in columns()) % P

    # The degree in the cyclic index is twelve. Each entry has leading
    # coefficient 1/(row-col+1)!, and the sums of lower powers vanish.
    leading = determinant([[pow(factorial(row - col + 1), -1, P)
                            for col in range(3)] for row in range(3, 6)])
    assert direct == leading == 6
    print("Six-dimensional determinant norm:", direct)


def check_two_moving_columns(p):
    m = (p + 1) // 2
    total = sum(comb(j, m - 1) ** 2 - comb(j, m - 2) * comb(j, m)
                for j in range(p)) % p
    prediction = -pow(m * factorial(m - 1) ** 2, -1, p) % p
    assert total == prediction and total != 0
    return total


if __name__ == "__main__":
    main()
    for prime in (13, 17, 19, 23, 29, 31, 37, 41, 43, 47):
        print(f"p={prime} two-moving-column norm: {check_two_moving_columns(prime)}")
