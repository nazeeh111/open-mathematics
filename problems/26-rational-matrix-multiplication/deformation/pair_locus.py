"""Rank-one loci in the three pair spans of the fixed rational baseline."""
from itertools import combinations
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from local_rank import pack, rank, mod3, short_circuits


def wedge(u,v):
    return [(u[i]*v[j]-u[j]*v[i])%3 for i,j in combinations(range(16),2)]


def packed_product(a,b):
    positive, negative = pack(b)
    one = two = 0
    for value in reversed(a):
        one <<= len(b)
        two <<= len(b)
        if value == 1:
            one |= positive
            two |= negative
        elif value == 2:
            one |= negative
            two |= positive
    return one,two


def main():
    data = json.loads((ROOT/'baseline48.json').read_text())
    forms = [[[mod3(x) for x in v] for v in t] for t in data]
    for axis in range(3):
        rows = []
        for u,v in combinations(forms,2):
            a,b = (axis+1)%3,(axis+2)%3
            rows.append(packed_product(wedge(u[a],v[a]),wedge(u[b],v[b])))
        assert rank(rows) == len(rows) == 1128
        circuits = short_circuits([pack(t[axis]) for t in forms])
        shortest = min((i|j).bit_count() for i,j in combinations(circuits,2))
        assert shortest == 6
        print('Mode', axis+1, 'independent exterior products:',len(rows),
              'minimum union of two short circuits:',shortest,flush=True)


if __name__=='__main__':
    main()
