"""Exact two-copy upper bounds for four-uniform eight-site mixed states."""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def sector_constraints(d):
    # Coordinates are 1,P5,P6,P7,P8. P_s is mean subset purity.
    def polynomial(coeff):
        return (sum(Q(coeff[s], d**s) for s in range(5)), *coeff[5:])

    forms = {}
    for k in range(9):
        coeff = [0] * 9
        for i in range(k + 1):
            for j in range(8 - k + 1):
                coeff[i + j] += (-1)**i * comb(k, i) * comb(8-k, j)
        forms['swap', k] = polynomial(coeff)
    for s in range(5, 9):
        # Average squared correlation of exact support s in a normalized
        # local Hilbert-Schmidt basis, by inclusion-exclusion.
        coeff = [(-1)**(s-i) * comb(s, i) * d**i if i <= s else 0 for i in range(9)]
        forms['correlation', s] = polynomial(coeff)
    return forms


def solve(matrix, target):
    a = [[Q(x) for x in row] + [Q(t)] for row, t in zip(matrix, target)]
    for i in range(len(a)):
        pivot = next((j for j in range(i, len(a)) if a[j][i]), None)
        if pivot is None:
            return None
        a[i], a[pivot] = a[pivot], a[i]
        z = a[i][i]
        a[i] = [x/z for x in a[i]]
        for j, row in enumerate(a):
            if j != i:
                z = row[i]
                a[j] = [x-z*y for x, y in zip(row, a[i])]
    return [row[-1] for row in a]


def certificate(d):
    forms = sector_constraints(d)
    best = None
    for labels in combinations(forms, 4):
        lines = [forms[key] for key in labels]
        weights = solve(list(zip(*(line[1:] for line in lines))), [0, 0, 0, -1])
        if weights is None or min(weights) < 0:
            continue
        bound = sum(w*line[0] for w, line in zip(weights, lines))
        if best is None or bound < best[0]:
            best = (bound, [(k,w) for k,w in zip(labels,weights) if w])
    return best


if __name__ == '__main__':
    for dim in (2,3):
        print(dim, certificate(dim))
