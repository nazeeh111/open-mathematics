"""Exact modular certificates for paired spans of two DPS isotropy copies.

The gauge acts in the trace convention. The original and changed paired
spans contain the same 16-dimensional target slice space. Their 96 columns
thus span at most 80 dimensions over Q. A modular 80-pivot basis is valid
over Q, and both the line coordinates and the minor map reduce in that basis.

Under the cross-seed noncontainment checks, any combination of known squares
using p and q nonzero coefficients from the two copies has rank at least
2(max(p,q)+1)-p-q when both sides occur, by Sylvester's rank inequality.
With a single side it has rank equal to support size. Thus the 96 squares
are independent, and a dimension-96 minor kernel contains no other squares.
"""

from fractions import Fraction
from itertools import combinations
import json
import random

from pair_locus import ROOT, pack, packed_product, rank, wedge
from local_rank import plus


def matrix(vector):
    return [vector[i:i+4] for i in range(0, 16, 4)]


def mul(a, b, prime=3):
    return [[sum(x*y for x,y in zip(row,col)) % prime for col in zip(*b)] for row in a]


def inverse(a, prime=3):
    rows = [row[:] + [int(i == j) for j in range(4)] for i, row in enumerate(a)]
    for j in range(4):
        pivot = next((i for i in range(j,4) if rows[i][j]), None)
        if pivot is None:
            return None
        rows[j],rows[pivot] = rows[pivot],rows[j]
        rows[j] = [pow(rows[j][j],-1,prime) * x % prime for x in rows[j]]
        for i in range(4):
            if i != j:
                rows[i] = [(x-rows[i][j]*y)%prime for x,y in zip(rows[i],rows[j])]
    return [row[4:] for row in rows]


def gauge(seed, prime=3):
    rng = random.Random(seed)
    copies = []
    while len(copies) < 3:
        a = [[rng.randrange(prime) for _ in range(4)] for _ in range(4)]
        if b := inverse(a,prime):
            copies.append((a,b))
    return copies


def flatten(a):
    return [x for row in a for x in row]


def basis_and_coords(columns):
    pivots = {}
    selected, coords = [], []
    for i, (pos, neg) in enumerate(columns):
        row = pos << 96, neg << 96
        while (pivot := (row[0] | row[1]).bit_length()-1) >= 96:
            coefficient = 2 if row[1] >> pivot else 1
            if pivot not in pivots:
                encode = 1 << len(selected)
                encoded = (row[0] | encode,row[1])
                pivots[pivot] = encoded if coefficient==1 else encoded[::-1]
                selected.append(i)
                row = encode,0
                break
            row = plus(row, pivots[pivot][::-1] if coefficient==1 else pivots[pivot])
        else:
            row = row[::-1]
        coords.append(row)
    return selected,coords


def three_bases(forms):
    rng = random.Random(7316)
    for _ in range(256):
        remaining = list(range(48))
        rng.shuffle(remaining)
        partition = []
        for _ in range(2):
            indices = []
            for i in remaining:
                if rank([forms[j] for j in (*indices,i)]) > len(indices):
                    indices.append(i)
                if len(indices)==16:
                    break
            partition.append(indices)
            remaining = [i for i in remaining if i not in indices]
        partition.append(remaining)
        if all(len(ids)==16 and rank([forms[i] for i in ids])==16 for ids in partition):
            return [[i+1 for i in ids] for ids in partition]
    raise AssertionError("No three-basis partition in finite greedy search")


def pack5(vector):
    out = [0,0,0]
    for i,x in enumerate(vector):
        x %= 5
        for j in range(3):
            if x>>j&1:
                out[j] |= 1<<i
    return tuple(out)


def plus5(x,y):
    # Bit-sliced binary addition followed by conditional subtraction of five.
    a,b,c = x
    d,e,f = y
    s0 = a^d
    t = a&d
    s1 = b^e^t
    u = (b&e)|(t&(b^e))
    s2 = c^f^u
    s3 = (c&f)|(u&(c^f))
    reduce = s3 | (s2 & (s1|s0))
    borrow = reduce & ~s0
    return s0^reduce,s1^borrow,s2^reduce^(borrow&~s1)


def times_table5(row):
    double = plus5(row,row)
    return row,double,plus5(double,row),plus5(double,double)


def rank5(rows, keep=False):
    pivots = {}
    selected = []
    for i,row in enumerate(rows):
        while (pivot := (row[0]|row[1]|row[2]).bit_length()-1) >= 0:
            x = sum(((plane>>pivot)&1)<<k for k,plane in enumerate(row))
            if pivot not in pivots:
                table = times_table5(row)
                pivots[pivot] = tuple(table[(-k*pow(x,-1,5))%5-1] for k in range(1,5))
                selected.append(i)
                break
            row = plus5(row,pivots[pivot][x-1])
    return selected if keep else len(pivots)


def product5(a,b):
    multiples = [pack5([j*x for x in b]) for j in range(5)]
    result = [0,0,0]
    for value in reversed(a):
        for j in range(3):
            result[j] = (result[j]<<len(b)) | multiples[value%5][j]
    return tuple(result)


def wedge5(a,b):
    return [(a[i]*b[j]-a[j]*b[i])%5 for i,j in combinations(range(16),2)]


def check5(axis, terms):
    a,b = (axis+1)%3,(axis+2)%3
    columns = [product5(t[a],t[b]) for t in terms]
    selected = rank5(columns,keep=True)
    print('Mode',axis+1,'paired dimension',len(selected),flush=True)
    assert len(selected)==80
    for i in (0,48):
        own = columns[i:i+48]
        other = columns[48-i:96-i]
        assert rank5(own) == 48
        assert all(rank5([*own,x]) == 49 for x in other)
    print('Mode',axis+1,'both seeds independent and all opposite columns outside',flush=True)
    quadratic = rank5(product5(wedge5(terms[i][a],terms[j][a]),
                               wedge5(terms[i][b],terms[j][b]))
                      for i,j in combinations(selected,2))
    print('Mode',axis+1,'quadratic minor rank',quadratic,'of',3240,
          'kernel',3240-quadratic,flush=True)


def check(axis, terms):
    a,b = (axis+1)%3,(axis+2)%3
    print('Mode',axis+1,'first-factor bases',three_bases([pack(t[axis]) for t in terms[:48]]),flush=True)
    columns = [packed_product(t[a],t[b]) for t in terms]
    for i in (0,48):
        own = columns[i:i+48]
        other = columns[48-i:96-i]
        assert rank(own) == 48
        assert all(rank([*own,x]) == 49 for x in other)
    print('Mode',axis+1,'both seeds independent and all opposite columns outside',flush=True)
    selected, coord = basis_and_coords(columns)
    print('Mode',axis+1,'paired dimension',len(selected),flush=True)
    for i, (pos,neg) in enumerate(coord):
        vectors = [columns[j] for j in selected]
        row = (0,0)
        for j, x in enumerate(vectors):
            if (pos|neg)>>j&1:
                row = plus(row,x[::-1] if neg>>j&1 else x)
        assert row == columns[i]
    indices = list(range(len(selected)))
    orientations = [[1 if pos>>i&1 else 2 if neg>>i&1 else 0 for i in indices]
                    for pos,neg in coord]
    veronese = rank(pack([c[i]*c[j] for i in indices for j in range(i,len(indices))])
                    for c in orientations)
    print('Mode',axis+1,'Veronese dimension',veronese,flush=True)
    quadratic = rank(packed_product(wedge(terms[i][a],terms[j][a]),
                                    wedge(terms[i][b],terms[j][b]))
                     for i,j in combinations(selected,2))
    total = len(selected)*(len(selected)+1)//2
    print('Mode',axis+1,'quadratic minor rank',quadratic,'of',total,
          'kernel',total-quadratic,flush=True)



def main():
    import argparse
    p = argparse.ArgumentParser()
    p.add_argument('--mode',choices=(1,2,3),type=int)
    p.add_argument('--bases-only',action='store_true')
    p.add_argument('--seed',type=int,default=20261203)
    p.add_argument('--prime',type=int,choices=(3,5),default=3)
    args = p.parse_args()
    data = json.loads((ROOT/'baseline48.json').read_text())
    prime = args.prime
    def residue(value):
        x = Fraction(value)
        return x.numerator * pow(x.denominator,-1,prime) % prime
    terms = [[[residue(x) for x in v] for v in t] for t in data]
    terms = [[a,b,flatten(zip(*matrix(c)))] for a,b,c in terms]
    changes = gauge(args.seed,prime)
    print('Prime',prime,'gauge X,Y,Z:', [x for x,_ in changes],flush=True)
    changed = [[flatten(mul(mul(changes[i][0],matrix(v),prime),changes[(i+1)%3][1],prime))
                for i,v in enumerate(term)] for term in terms]
    for mode in [args.mode] if args.mode else (1,2,3):
        if args.bases_only:
            print('Mode',mode,'first-factor bases',three_bases([pack(t[mode-1]) for t in terms]))
        else:
            if prime==3:
                check(mode-1,terms+changed)
            else:
                check5(mode-1,terms+changed)


if __name__=='__main__':
    main()
