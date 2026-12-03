"""Verify a witness against uniform rejection deletion from seven to six draws."""

from fractions import Fraction as Q
from itertools import combinations
from math import comb

MASS = {
    (0, 1): 7809,
    (0, 6): 216368,
    (1, 2): 33691,
    (1, 3): 71599,
    (1, 4): 65567,
    (1, 6): 51549,
    (2, 5): 187603,
    (3, 4): 50293,
    (3, 5): 122638,
    (4, 6): 192883,
}
SCALE = 10**6
RATIO = Q(867, 1000)


def zeros(word, n):
    return tuple(i for i in range(n) if i not in word)


def counts(word, comparator, n):
    selections = sum(i < j for i, j in zip(word, comparator))
    rejections = sum(i < j for i, j in zip(zeros(word, n), zeros(comparator, n)))
    return selections, rejections


def prophet(n, q):
    # The capped binomial mean is 2 minus the expected deficit below two.
    return 2 - 2 * (1 - q)**n - n * q * (1 - q)**(n - 1)


def long_slack(comparator):
    high = low = 0
    for word, mass in MASS.items():
        h, j = counts(word, comparator, 7)
        high += mass * h
        low += mass * j
    # B_7 already has degree-seven Bernstein coefficients min(j, 2).
    # An affine function a+bq has Bernstein coefficients a+bj/7.
    return [
        Q(high, SCALE) + Q(2 * SCALE - high + low, SCALE) * Q(j, 7)
        - RATIO * min(j, 2)
        for j in range(8)
    ]


def split_half(coefficients):
    left = [coefficients[0]]
    right = [coefficients[-1]]
    while len(coefficients) > 1:
        coefficients = [
            (a + b) / 2 for a, b in zip(coefficients, coefficients[1:])
        ]
        left.append(coefficients[0])
        right.append(coefficients[-1])
    return left, right[::-1]


def certify_nonnegative(coefficients, depth=0):
    if all(c >= 0 for c in coefficients):
        return 1
    assert depth < 20, "Bernstein cover did not close"
    left, right = split_half(coefficients)
    return certify_nonnegative(left, depth + 1) + certify_nonnegative(right, depth + 1)


def projected_ratio(comparator, q):
    result = 0
    for word, mass in MASS.items():
        for zero in zeros(word, 7):
            projected = tuple(i - (i > zero) for i in word)
            h, j = counts(projected, comparator, 6)
            result += Q(mass, 5 * SCALE) * (h + q * (2 - h + j))
    return result / prophet(6, q)


def main():
    if not __debug__:
        raise SystemExit("Run this verifier without Python optimization (-O).")
    assert sum(MASS.values()) == SCALE
    assert all(value > 0 for value in MASS.values())
    comparators = list(combinations(range(7), 2))
    cover = sum(certify_nonnegative(long_slack(word)) for word in comparators)
    short_ratio = projected_ratio((3, 5), Q(53, 100))
    assert short_ratio < RATIO
    print(f"Seven-draw lower bound {RATIO} certified across {len(comparators)} cuts ({cover} intervals).")
    print(f"Projected six-draw ratio at the witness cut: {short_ratio} < {RATIO}.")


if __name__ == "__main__":
    main()
