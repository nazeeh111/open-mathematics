"""Integer verification of weight-enumerator lower bounds over F5.

Run python3 verify.py certificate.json. A certificate lists the integer
multipliers of the margin, transform and optional profile equations, in
that order. Symmetric arrays stand for averages under reversing a graph.
"""
import json
import sys
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path


def choose(n, r):
    return comb(n, r) if 0 <= r <= n else 0


def verify(cert, signatures):
    n, scale = cert['n'], cert['scale']
    permitted = {(0,i,j) for i in range(1,14) for j in range(i,14) if i+j <= 6}
    permitted.update({(1,1,1), (1,1,2), (1,2,2), (1,1,3)})
    if n != 13 or cert['profiles'] is not True or not {tuple(x) for x in cert['zeros']} <= permitted:
        raise ValueError('Unsupported hypotheses')
    if type(scale) != int or scale <= 0 or any(type(v) != int for v in cert['y']):
        raise ValueError('Expected positive integer scale and integer multipliers')
    y = iter(cert['y'])
    pairs = list(combinations_with_replacement(range(n + 1), 2))
    size = [comb(n, i) * 4**i for i in range(n + 1)]
    reduced = {(k, i, j): int((k, i, j) == (0, n, n)) * scale
               for k in range(2) for i, j in pairs}
    total = 0
    for k in range(2):
        for i in range(n + 1):
            mult = next(y)
            total += mult * size[i]
            for j in range(n + 1):
                reduced[k, min(i, j), max(i, j)] -= mult

    kernel = [[sum((-1)**s * 4**(i-s) * choose(a, s) * choose(n-a, i-s)
                   for s in range(i + 1)) for a in range(n + 1)] for i in range(n + 1)]
    for i, j in pairs:
        mult = next(y)
        reduced[1, i, j] -= mult * 5**n
        for a, b in pairs:
            coef = kernel[i][a] * kernel[j][b]
            if a != b:
                coef += kernel[i][b] * kernel[j][a]
            reduced[0, a, b] += mult * coef
    if cert['profiles']:
        for k in range(2):
            endpoint, mixed = [0], [0]
            for w in range(1, n + 1):
                a, b = next(y), next(y)
                endpoint.append(a)
                mixed.append(b)
                reduced[k,1,w] += (n-1)*a
                reduced[k,min(2,w),max(2,w)] += b
            # Use every ordered weak composition, independent of the solver's
            # sorted representation. Collapse equal unordered profiles once.
            penalties = {}
            def compositions(m, length):
                if length == 1:
                    yield (m,)
                else:
                    for first in range(m+1):
                        for tail in compositions(m-first, length-1):
                            yield (first, *tail)
            for zero, left, right, *ratios in compositions(n,7):
                endpoints = (n-zero-left, n-zero-right)
                others = [n-zero-r for r in ratios]
                if 0 in endpoints or 0 in others:
                    continue
                price = -4*(sum(endpoint[w] for w in endpoints) + sum(mixed[w] for w in others))
                key = (zero,*sorted((left,right)),*sorted(ratios))
                forbidden = False
                if k == 0:
                    for index, weight in enumerate(others):
                        if weight == 5:
                            signature = tuple(sorted((left,right))+sorted(ratios[:index]+ratios[index+1:]))
                            if signature not in signatures:
                                forbidden = True
                penalties[key] = 0 if forbidden else min(0,price)*comb(n,2)
            total += sum(penalties.values())
    if next(y,None) is not None:
        raise ValueError('Unexpected multiplier count')
    vanish = {tuple(t) for t in cert['zeros']}
    for (k,i,j), coefficient in reduced.items():
        if i == 0:
            total += coefficient * int(j == 0)
        elif (k,i,j) not in vanish and coefficient < 0:
            total += coefficient * min(size[i], size[j])
    if total != cert['lowerNumerator'] or total <= 0:
        raise ValueError('Invalid lower bound')
    return total,scale


if __name__ == '__main__':
    cert = json.loads(Path(sys.argv[1]).read_text())
    signatures = {tuple(row) for row in json.loads(Path(sys.argv[2]).read_text())}
    print('Lower numerator and denominator:',verify(cert,signatures))
