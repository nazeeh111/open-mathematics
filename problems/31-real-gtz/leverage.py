"""Check the four orbit invariants independently of the Lean representatives."""

from fractions import Fraction as F
from itertools import combinations
from math import prod

from examples import E, det, ones, u, v

# Use the rational directions and row weights from the Gram tests.
MODELS = [
    ("A", E + [ones]*3, [1]*3 + [F(5, 9)]*3, F(43, 36)),
    ("B", E + [ones, (0, 1, 1), (0, 1, 1)], [1]*4 + [u]*2, F(929, 972)),
    ("B transpose", E + [E[0], ones, ones], [1, 1/u, 1/u, 1, 1, 1], F(961, 972)),
    ("C", E + [ones, ones, (1, 1, 0)], [1, 1, v/u, v, v, u], F(183, 196)),
]


def lengths(rows, weights):
    """Squared row norms after whitening, from the twenty squared minors."""
    minors = {
        j: prod(weights[i] for i in j) * det([rows[i] for i in j])**2
        for j in combinations(range(6), 3)
    }
    total = sum(minors.values(), F(0))
    return [sum(n for j, n in minors.items() if i in j) / total for i in range(6)]


def main():
    found = set()
    for name, rows, weights, expected in MODELS:
        d = lengths(rows, weights)
        value = sum(x**3 for x in d)
        if sum(d) != 3 or value != expected or value in found:
            raise ValueError((name, d, value))
        found.add(value)
        print(name, *d, "sum of cubes", value)


if __name__ == "__main__":
    main()
