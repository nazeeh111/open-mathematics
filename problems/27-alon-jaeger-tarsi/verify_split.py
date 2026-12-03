"""Verify the integer lower bounds for the F5 graph-code enumerators."""
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json


def kernel(n, degree, weight):
    return sum((-1)**j * 4**(degree-j) * comb(weight,j) * comb(n-weight,degree-j)
               for j in range(max(0, degree-n+weight), min(degree,weight)+1))


def verify(n):
    path = Path(__file__).parent / 'certificates' / f'n{n}.json'
    cert = json.loads(path.read_text())
    pairs = list(combinations_with_replacement(range(n+1), 2))
    zeros = {(0,i,j) for i,j in pairs if i > 0 and i+j <= 6}
    zeros.update((1,i,j) for i,j in pairs if 0 < i <= j <= 2)
    supplied = {tuple(triple) for triple in cert['zeros']}
    if cert['n'] != n or cert['profiles'] or not supplied <= zeros:
        raise ValueError('Certificate exceeds the proved hypotheses')
    scale = cert['scale']
    weights = cert['y']
    if type(scale) != int or scale <= 0 or any(type(x) != int for x in weights):
        raise ValueError('Integer multipliers and a positive scale are required')
    if len(weights) != 2*(n+1)+len(pairs):
        raise ValueError('Unexpected equation count')
    y = iter(weights)
    sizes = [comb(n,i)*4**i for i in range(n+1)]
    costs = {(k,i,j): 0 for k in range(2) for i,j in pairs}
    costs[0,n,n] = scale
    lower = 0
    for k in range(2):
        for i, size in enumerate(sizes):
            mult = next(y)
            lower += mult * size
            for j in range(n+1):
                costs[k,min(i,j),max(i,j)] -= mult
    table = [[kernel(n,i,a) for a in range(n+1)] for i in range(n+1)]
    for i,j in pairs:
        mult = next(y)
        costs[1,i,j] -= mult * 5**n
        for a,b in pairs:
            entry = table[i][a]*table[j][b]
            if a != b:
                entry += table[i][b]*table[j][a]
            costs[0,a,b] += mult * entry
    for key,cost in costs.items():
        _,i,j = key
        if i == 0:
            lower += cost * int(j == 0)
        elif key not in supplied:
            lower += min(0,cost) * min(sizes[i],sizes[j])
    if lower != cert['lowerNumerator'] or lower <= 0:
        raise ValueError(f'Insufficient bound in dimension {n}')
    return lower, scale


if __name__ == '__main__':
    for dimension in (10,11,12):
        numerator,denominator = verify(dimension)
        print(f'n={dimension}: W[n,n] >= {numerator}/{denominator}')
