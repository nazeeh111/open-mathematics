"""Check that the split transform and proved zero cells admit a rational point at 13."""
import json
from fractions import Fraction
from math import comb
from pathlib import Path
from split_certificate import krawtchouk


def check():
    data = json.loads((Path(__file__).parent/'certificates/relaxation-13.json').read_text())
    n = 13
    W,V = [[[Fraction(z) for z in row] for row in data[k]] for k in ('W','V')]
    K = [[krawtchouk(n,i,a) for a in range(n+1)] for i in range(n+1)]
    for side,table in enumerate((W,V)):
        if len(table) != n+1 or any(len(row) != n+1 for row in table):
            return False
        for i,row in enumerate(table):
            if min(row) < 0 or sum(row) != comb(n,i)*4**i or row[0] != int(i == 0):
                return False
            for j,z in enumerate(row):
                if z != table[j][i]:
                    return False
                if i and j and ((side == 0 and i+j <= 6) or (side == 1 and max(i,j) <= 2)) and z:
                    return False
    for i in range(n+1):
        for j in range(n+1):
            expected = sum(K[i][a]*K[j][b]*W[a][b] for a in range(n+1) for b in range(n+1))
            if expected != 5**n * V[i][j]:
                return False
    return W[n][n] == 0


if __name__ == '__main__':
    if not check():
        raise ValueError('Invalid rational relaxation witness')
    print('Dimension 13 satisfies the split relaxation exactly with W[13,13] = 0')
