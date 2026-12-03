"""Verify an exact rational feasibility witness for the dimension-14 relaxation."""
from fractions import Fraction
from itertools import combinations_with_replacement
from math import comb
from pathlib import Path
import json
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent.parent))
from split_certificate import krawtchouk


def valid(path, signatures):
    n = 14
    data = json.loads(path.read_text())
    W,V = [[[Fraction(z) for z in row] for row in data[key]] for key in ('W','V')]
    kernel = [[krawtchouk(n,i,a) for a in range(n+1)] for i in range(n+1)]
    for side,table in enumerate((W,V)):
        if len(table) != n+1 or any(len(row) != n+1 for row in table):
            return False
        for i,row in enumerate(table):
            if row[0] != int(i == 0) or min(row) < 0 or sum(row) != comb(n,i)*4**i:
                return False
            for j,z in enumerate(row):
                if z != table[j][i]:
                    return False
                if i and j and z and ((side == 0 and i+j <= 6) or
                    (side == 1 and (max(i,j) <= 2 or sorted((i,j)) == [1,3]))):
                    return False
        endpoints,mixed = [0]*(n+1),[0]*(n+1)
        total = 0
        for *profile,value in data['profiles'][('W','V')[side]]:
            z,s,t,*r = profile
            count = Fraction(value)
            if min(profile) < 0 or len(r) != 4 or sum(profile) != n or count < 0:
                return False
            total += count
            for x in (s,t):
                endpoints[n-z-x] += count
            for k,x in enumerate(r):
                w = n-z-x
                mixed[w] += count
                if side == 0 and w == 5 and tuple(sorted([s,t])+sorted(r[:k]+r[k+1:])) not in signatures:
                    return False
        if total != comb(n,2) or 0 != endpoints[0] or 0 != mixed[0]:
            return False
        for j in range(1,n+1):
            if 4*endpoints[j] != (n-1)*table[1][j] or 4*mixed[j] != table[2][j]:
                return False
    for i,j in combinations_with_replacement(range(n+1),2):
        if sum(kernel[i][a]*kernel[j][b]*W[a][b] for a in range(n+1) for b in range(n+1)) != 5**n*V[i][j]:
            return False
    return W[n][n] == 0


if __name__ == '__main__':
    allowed = {tuple(s) for s in json.loads(Path(sys.argv[1]).read_text())}
    if not valid(Path(__file__).with_name('relaxation14.json'),allowed):
        raise ValueError('Invalid dimension-14 relaxation point')
    print('Exact dimension-14 profile relaxation feasible with W[14,14] = 0')
