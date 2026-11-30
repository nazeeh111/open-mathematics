"""Exact fixed counts and sizes of the odd-character blocks of the scaled test."""
from collections import Counter
from itertools import product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from verify_dependence import determinant, multiply, IDENTITY

# Ascending coefficients of the fifteenth cyclotomic polynomial.
PHI = [1, -1, 0, 1, -1, 1, 0, -1, 1]
UNITS = [1, 2, 4, 7, 8, 11, 13, 14]


def multiplicity(weights):
    coeff = weights.copy()
    for d in range(14, 7, -1):
        lead = coeff[d]
        for j, value in enumerate(PHI):
            coeff[d-8+j] -= lead * value
    assert not any(coeff[1:]) and coeff[0] % 375 == 0
    return coeff[0] // 375


def main():
    mat = [[multiply(a, b) for b in range(256)] for a in range(256)]
    sl = [a for a in range(256) if determinant(a) == 1]
    powers = [IDENTITY]
    for _ in range(4):
        powers.append(mat[powers[-1]][22])
    assert len(set(powers)) == 5 and mat[powers[-1]][22] == IDENTITY
    scalars = [IDENTITY, 130, 195]
    assert mat[130][130] == 195 and mat[130][195] == IDENTITY

    fixed_indices = Counter()
    trace = {}
    for i, j, k, l in product(range(5), range(5), range(5), range(3)):
        a, b = powers[i], powers[j]
        c = mat[powers[k]][scalars[l]]
        f = sum(mat[mat[a][v]][c] == v for v in range(256))
        f *= sum(mat[mat[a][s]][b] == s for s in sl)
        fixed_indices[f] += 1
        trace[i,j,k,l] = f * (f+1) // 2
    blocks = {}
    for b,c,e in product(range(5),range(5),range(3)):
        a = (b+c) % 5
        counts = [0] * 15
        for (i,j,k,l), tr in trace.items():
            counts[(-3*(a*i+b*j+c*k)-5*e*l) % 15] += tr
        blocks[b,c,e] = multiplicity(counts)
    print('fixed-index histogram:', sorted(fixed_indices.items()))
    seen = set()
    total = 0
    for key,d in blocks.items():
        if key in seen:
            continue
        b,c,e = key
        orbit = {(u*b%5,u*c%5,u*e%3) for u in UNITS}
        assert all(blocks[k] == d for k in orbit)
        seen.update(orbit)
        total += len(orbit)*d
        print('character', key, 'conjugates', len(orbit), 'coordinates', d)
    assert len(seen) == 75 and total == 23597088
    print('sum over the 75 target-compatible characters:', total)


if __name__ == '__main__':
    main()
