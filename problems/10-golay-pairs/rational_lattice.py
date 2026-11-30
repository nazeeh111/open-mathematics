"""Extract and exactly replay the normalized real lossless-lattice parameters.

Run python3 rational_lattice.py for the two inequivalent length-10 seeds
and the length-26 seed of Borwein and Ferguson, Theorem 1.2.
"""

from fractions import Fraction
from math import prod

from deflate import pair_from_quads


def extract(x, y):
    if len(x) != len(y) or not x or any(abs(v) != 1 for row in (x, y) for v in row):
        raise ValueError("expected two nonempty binary rows of equal length")
    # Independent sign changes set both first entries to +1.
    x = [v * x[0] for v in x]
    y = [v * y[0] for v in y]
    a = [Fraction(v + w, 2) for v, w in zip(x, y)]
    b = [Fraction(v - w, 2) for v, w in zip(x, y)]
    original = a[:], b[:]
    parameters = []
    while len(a) > 1:
        if a[0] != 1 or b[0] != 0 or a[-1] != 0:
            raise ValueError("required endpoint relation failed")
        q = b[1]
        parameters.append(q)
        norm = 1 + q * q
        a, b = (
            [(v + q * w) / norm for v, w in zip(a[:-1], b[1:])],
            [(w - q * v) / norm for v, w in zip(a[:-1], b[1:])],
        )
    if (a, b) != ([1], [0]):
        raise ValueError("lattice reduction failed to reach the normalized constant")
    for q in reversed(parameters):
        a, b = (
            [v - q * w for v, w in zip(a, b)] + [0],
            [0] + [q * v + w for v, w in zip(a, b)],
        )
    if (a, b) != original or prod(1 + q * q for q in parameters) != len(x):
        raise ArithmeticError("exact reconstruction or energy check failed")
    return parameters


def main():
    for n, spec in [
        (10, "P P -P Q Q*"),
        (10, "P Q -Q* P* Q"),
        (26, "P P P Q -P P P -Q -P P -P Q Q*"),
    ]:
        rows = [
            [1 - 2 * ((mask >> j) & 1) for j in range(n)]
            for mask in pair_from_quads(spec.split())
        ]
        parameters = extract(*rows)
        print(n, "nonzero parameters in peeling order:", *(q for q in parameters if q))


if __name__ == "__main__":
    main()
