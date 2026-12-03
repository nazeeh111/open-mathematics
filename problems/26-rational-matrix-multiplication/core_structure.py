"""Exact slice-space analysis of the selected 16 DPS terms."""
from fractions import Fraction as Q
from itertools import product
import json
from pathlib import Path
import random

SLOTS = (4, 9, 12, 15, 17, 19, 22, 25, 28, 32, 34, 35, 38, 40, 44, 48)


def flatten(matrix):
    return [x for row in matrix for x in row]


def matmul(left, right):
    return [[sum(a * b for a, b in zip(row, col)) for col in zip(*right)]
            for row in left]


def insert(basis, row, prime=None):
    residual = list(map(Q, row)) if prime is None else [x % prime for x in row]
    for j in range(len(residual)):
        x = residual[j]
        if x and j not in basis:
            basis[j] = ([a / x for a in residual] if prime is None
                        else [a * pow(x, -1, prime) % prime for a in residual])
            return True
        if x:
            residual = [a - x * b for a, b in zip(residual, basis[j])]
            if prime is not None:
                residual = [a % prime for a in residual]
    return False


def pivot_columns(rows):
    basis = {}
    for row in rows:
        insert(basis, row)
    return sorted(basis)


def inverse(matrix):
    n = len(matrix)
    rows = [list(map(Q, row)) + [Q(i == j) for j in range(n)]
            for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        value = rows[j][j]
        rows[j] = [a / value for a in rows[j]]
        for i in range(n):
            if i != j and rows[i][j]:
                value = rows[i][j]
                rows[i] = [a - value * b for a, b in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def core():
    data = json.loads(Path(__file__).with_name('baseline48.json').read_text())
    terms = [[[Q(x) for x in row] for row in data[i - 1]] for i in SLOTS]
    coords = [pivot_columns(term[mode] for term in terms) for mode in range(3)]
    assert tuple(map(len, coords)) == (8, 8, 8)
    return [[[sum(term[0][i] * term[1][j] * term[2][k] for term in terms)
              for k in coords[2]] for j in coords[1]] for i in coords[0]]


def normalized(slices, rng):
    n = len(slices[0])
    weights = [1] * len(slices)
    while True:
        sample = [[sum(w * a[i][j] for w, a in zip(weights, slices))
                   for j in range(n)] for i in range(n)]
        candidate = inverse(sample)
        if candidate:
            return [matmul(a, candidate) for a in slices], weights
        weights = [rng.randint(-3, 3) for _ in slices]


def main():
    x = core()
    rng = random.Random(0)
    for axis in range(3):
        ix = lambda i, j, k: (i, j, k)[-axis:] + (i, j, k)[:-axis] if axis else (i, j, k)
        def entry(i, j, k):
            a, b, c = ix(i, j, k)
            return x[a][b][c]
        slices = [[[entry(i, j, k) for k in range(8)] for j in range(8)] for i in range(8)]
        operators, weights = normalized(slices, rng)
        prime = 101
        operators = [[[a.numerator * pow(a.denominator, -1, prime) % prime
                       for a in row] for row in matrix] for matrix in operators]
        algebra = [flatten(a) for a in operators]
        print('axis', axis, 'weights', weights, 'prime', prime)
        basis = {}
        for row in algebra:
            insert(basis, row, prime)
        assert len(basis) == 8
        frontier = operators
        while frontier and len(basis) < 64:
            new = []
            for a, b in product(operators, frontier):
                c = matmul(a, b)
                row = flatten(c)
                if insert(basis, row, prime):
                    new.append([[x % prime for x in row] for row in c])
            print('closure dimension', len(basis))
            frontier = new
        equations = []
        for a, i, j in product(operators, range(8), range(8)):
            equations.append([int(i == k) * a[l][j] - int(j == l) * a[i][k]
                              for k, l in product(range(8), repeat=2)])
        basis = {}
        for row in equations:
            insert(basis, row, prime)
        print('commutant dimension upper bound', 64 - len(basis))


if __name__ == '__main__':
    main()
