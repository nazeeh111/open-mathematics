"""Verify the dimension-14 histogram point using exact rational arithmetic."""
from collections import defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement
import json
from math import comb
from pathlib import Path
import sys

N = 14


def krawtchouk(i, w):
    return sum((-1)**k * 4**(i-k) * comb(w,k) * comb(N-w,i-k)
               for k in range(max(0,i-N+w),min(i,w)+1))


def submatrices(shape, transpose):
    """Classify each row pair of these two columns by support and rank."""
    representatives = [(0,0),(1,0),(0,1),(1,1),(1,2),(1,3),(1,4)]
    tally = defaultdict(int)
    for j,k in combinations_with_replacement(range(7),2):
        multiplicity = comb(shape[j],2) if j == k else shape[j]*shape[k]
        a,b = representatives[j]
        c,d = representatives[k]
        # Within a populated full-support ratio class row scaling is immaterial.
        # The arbitrary labels 1,...,4 distinguish classes only by equality.
        rows = tuple(sorted((int(a!=0)+int(b!=0),int(c!=0)+int(d!=0))))
        cols = tuple(sorted((int(a!=0)+int(c!=0),int(b!=0)+int(d!=0))))
        sides = (cols,rows) if transpose else (rows,cols)
        tally[sides,(a*d-b*c)%5!=0] += multiplicity
    return tally


def check_histogram(table, data, side):
    endpoint = [Fraction(0)]*(N+1)
    mixed = [Fraction(0)]*(N+1)
    second = [[Fraction(0) for _ in range(N+1)] for _ in range(N+1)]
    subcounts = defaultdict(Fraction)
    for *shape,count in data:
        z,s,t,*r = shape
        amount = Fraction(count)
        if min(shape)<0 or sum(shape)!=N or s>t or r!=sorted(r) or amount<=0:
            raise ValueError('Invalid pair profile')
        a,b = N-z-s,N-z-t
        if min(a,b)==0 or any(N-z-k==0 for k in r):
            raise ValueError('Dependent column pair')
        endpoint[a] += amount
        endpoint[b] += amount
        second[a][b] += amount
        second[b][a] += amount
        for j,k in enumerate(r):
            w = N-z-k
            mixed[w] += amount
            if side=='W' and w==5 and (s,t,*sorted(r[:j]+r[j+1:]))!=(0,4,0,0,1):
                raise ValueError('Invalid weight-five signature')
        for key,number in submatrices(shape,side=='V').items():
            subcounts[key] += amount*number
    first = [v/4 for v in table[1]]
    if any(endpoint[i]!=(N-1)*first[i] or 4*mixed[i]!=table[2][i]
           for i in range(1,N+1)):
        raise ValueError('Invalid profile marginals')
    for i in range(1,N+1):
        second[i][i] += first[i]
    if any(sum(second[i])!=N*first[i] for i in range(1,N+1)):
        raise ValueError('Inconsistent total histogram size')
    # The omitted last count equals N minus the sum of the other counts.
    # Zero-mean bins have identically zero rows by nonnegativity.
    bins = [i for i in range(1,N+1) if first[i]]
    coordinates = bins[:-1]
    H = [[Fraction(1)]+[first[i] for i in coordinates]]
    H += [[first[i]]+[second[i][j] for j in coordinates] for i in coordinates]
    for i in range(len(H)):
        if H[i][i]<=0:
            raise ValueError('Nonpositive pivot on independent coordinates')
        for j in range(i+1,len(H)):
            for k in range(i+1,len(H)):
                H[j][k] -= H[j][i]*H[i][k]/H[i][i]
    # An integer subset count X also satisfies (X-floor(EX))(X-ceil(EX)) >= 0.
    for mask in range(1<<len(bins)):
        active = [w for j,w in enumerate(bins) if mask>>j & 1]
        mean = sum(first[w] for w in active)
        moment = sum(second[i][j] for i in active for j in active)
        k = int(mean)
        if moment < (2*k+1)*mean-k*(k+1):
            raise ValueError('Failed integer histogram inequality')
    return subcounts


def check(path):
    data=json.loads(Path(path).read_text())
    tables={k:[[Fraction(x) for x in row] for row in data[k]] for k in ('W','V')}
    counts={}
    for name,Z in tables.items():
        if len(Z)!=N+1 or any(len(row)!=N+1 for row in Z):
            raise ValueError('Wrong dimensions')
        for i,row in enumerate(Z):
            if min(row)<0 or row[0]!=int(i==0) or sum(row)!=comb(N,i)*4**i:
                raise ValueError('Incorrect margins')
            for j,v in enumerate(row):
                if v!=Z[j][i]:
                    raise ValueError('Array symmetry failed')
                a,b=sorted((i,j))
                forbidden = ((name=='W' and (a+b<=6 or i==j==N)) or
                             (name=='V' and (b<=2 or (a,b)==(1,3))))
                if a and forbidden and v:
                    raise ValueError('Nonzero forbidden cell')
        counts[name]=check_histogram(Z,data['profiles'][name],name)
    if counts['W']!=counts['V']:
        raise ValueError('Different transposed 2x2 submatrix inventories')
    K=[[krawtchouk(i,a) for a in range(N+1)] for i in range(N+1)]
    W,V=tables['W'],tables['V']
    for i,j in combinations_with_replacement(range(N+1),2):
        total=sum(K[i][a]*K[j][b]*W[a][b] for a in range(N+1) for b in range(N+1))
        if total!=5**N*V[i][j]:
            raise ValueError('MacWilliams identity failed')


if __name__=='__main__':
    check(sys.argv[1] if len(sys.argv)>1 else Path(__file__).with_name('relaxation14.json'))
    print('Dimension 14 passes the split, profile, transposition and histogram moment tests.')
