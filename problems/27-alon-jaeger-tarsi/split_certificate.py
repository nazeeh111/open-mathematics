"""Replay the F5 split-weight certificates using exact integers.

Usage: python3 split_certificate.py [n], for 6 <= n <= 12
The neighboring file split_multipliers.json stores one integer per equation.
"""
import json
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import sys


def krawtchouk(n, degree, weight):
    """Coefficient of z^degree in (1-z)^weight (1+4z)^(n-weight)."""
    return sum(
        (-1)**k * 4**(degree-k) * comb(weight, k) * comb(n-weight, degree-k)
        for k in range(max(0, degree-(n-weight)), min(weight, degree)+1)
    )


def reference(side, i, j):
    return (side, min(i, j), max(i, j))


def coefficients(n, multipliers):
    # Symmetrized arrays are allowed rational values. Every variable is nonnegative.
    variables = {}
    constants = {}
    for side in ('W', 'V'):
        for i, j in combinations_with_replacement(range(n+1), 2):
            vanishes = (
                i == 0 or
                (side == 'W' and (j <= 3 or i == j == n)) or
                (side == 'V' and j <= 2) or
                (side == 'W' and (i, j) in ((1, 4), (1, 5), (2, 4)))
            )
            key = reference(side, i, j)
            if vanishes:
                constants[key] = int(i == j == 0)
            else:
                variables[key] = 0

    used = 0
    right = 0

    def equation(terms, rhs):
        nonlocal used, right
        grouped = {}
        for key, coefficient in terms:
            if key in constants:
                rhs -= coefficient * constants[key]
            else:
                grouped[key] = grouped.get(key, 0) + coefficient
        if rhs == 0 and not any(grouped.values()):
            return
        multiplier = multipliers[used]
        used += 1
        right += multiplier * rhs
        for key, coefficient in grouped.items():
            variables[key] += multiplier * coefficient

    for side in ('W', 'V'):
        for i in range(n+1):
            equation([(reference(side, i, j), 1) for j in range(n+1)], comb(n, i)*4**i)

    k = [[krawtchouk(n, i, a) for a in range(n+1)] for i in range(n+1)]
    for i, j in combinations_with_replacement(range(n+1), 2):
        terms = [(reference('V', i, j), 5**n)]
        terms.extend(
            (reference('W', a, b), -k[i][a]*k[j][b])
            for a in range(n+1) for b in range(n+1)
        )
        equation(terms, 0)

    if used != len(multipliers):
        raise ValueError('Wrong certificate length')
    return variables, right


def main():
    path = Path(__file__).with_name('split_multipliers.json')
    data = json.loads(path.read_text())
    for n in ([int(sys.argv[1])] if len(sys.argv) == 2 else range(6, 13)):
        multipliers = data[str(n)]
        if not all(type(value) is int for value in multipliers):
            raise ValueError('Nonintegral multiplier')
        coeff, rhs = coefficients(n, multipliers)
        if min(coeff.values()) < 0 or rhs >= 0:
            raise ValueError('Failed Farkas inequality')
        print(f'n={n}, equations={len(multipliers)}, min coefficient={min(coeff.values())}, rhs={rhs}')


if __name__ == '__main__':
    main()
