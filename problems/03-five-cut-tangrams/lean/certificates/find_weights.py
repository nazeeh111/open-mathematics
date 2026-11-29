"""Discover rational position weights. Only discovery uses NumPy."""
from fractions import Fraction
from functools import reduce
from math import gcd, lcm
from pathlib import Path
import numpy as np


def tiles(word):
    for first in range(len(word)):
        for second in range(first + 1, len(word)):
            limit = min(second - first, len(word) - second)
            for size in range(1, limit + 1):
                if word[first + size - 1] != word[second + size - 1]:
                    break
                yield (*range(first, first + size), *range(second, second + size))


def certificate(word, offset):
    n = len(word)
    pairs = list(tiles(word))
    m = len(pairs)
    table = np.zeros((m + 1, n + m + 1))
    for i, pair in enumerate(pairs):
        table[i, list(pair)] = 1
        table[i, n + i] = 1
        table[i, -1] = 1 + offset * len(pair)
    table[-1, :n] = -1
    basis = list(range(n, n + m))
    for _ in range(10000):
        if table[-1, -1] > 5 + n * offset + 1e-7:
            solution = [Fraction(-offset)] * n
            for row, variable in enumerate(basis):
                if variable < n:
                    solution[variable] = Fraction(float(table[row, -1]) - offset).limit_denominator(10000)
            d = lcm(*(x.denominator for x in solution))
            weights = [int(d * x) for x in solution]
            if sum(weights) <= 5*d or any(sum(weights[j] for j in pair) > d for pair in pairs):
                raise ArithmeticError('Rounding failed exact verification')
            g = reduce(gcd, weights, d)
            return d // g, [x // g for x in weights]
        entering = np.flatnonzero(table[-1, :-1] < -1e-8)
        if not len(entering):
            return None
        col = int(entering[0])
        possible = np.flatnonzero(table[:-1, col] > 1e-8)
        ratios = table[possible, -1] / table[possible, col]
        lo = ratios.min()
        tied = possible[ratios <= lo + 1e-8]
        row = min(tied, key=lambda i: basis[i])
        basis[row] = col
        table[row] /= table[row, col]
        multiples = table[:, col].copy()
        multiples[row] = 0
        table -= multiples[:, None] * table[row]
    raise ArithmeticError('Pivot limit exceeded')


def main():
    here = Path(__file__).resolve().parent
    lines = []
    signed = 0
    for record in (here / 'residual-word-indices.tsv').read_text().splitlines():
        index, word = record.split()
        result = certificate(word, 0)
        if result is None:
            result = certificate(word, 1)
            signed += 1
        if result is None:
            raise ValueError(f'No separating weights for word {index}')
        scale, weights = result
        lines.append(f"{index}\t{scale}\t" + " ".join(map(str, weights)))
    (here / 'residual-weights.tsv').write_text('\n'.join(lines)+'\n')
    print(f'{len(lines)} exact certificates, {signed} required the signed search')


if __name__ == '__main__':
    main()
