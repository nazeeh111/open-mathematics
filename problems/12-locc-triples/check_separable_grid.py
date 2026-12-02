"""Validate an exact finite-grid dual witness for a triple of MES encodings.

JSON keys: gates (three d-by-d matrices), witness (d²-by-d²), subdivisions
(positive even integer). Each complex entry is [real, imag], with integers
or rational strings. Tensor indices use Alice first. No external packages.
"""
import argparse
from fractions import Fraction as Q
from itertools import product
import json
from math import lcm
from pathlib import Path

ZERO = (0,0)
ONE = (1,0)


def add(a,b):
    return (a[0]+b[0],a[1]+b[1])


def sub(a,b):
    return (a[0]-b[0],a[1]-b[1])


def conj(a):
    return (a[0],-a[1])


def mul(a,b):
    return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])


def scale(s,a):
    return (s*a[0],s*a[1])


def inner(a,b):
    result = ZERO
    for x,y in zip(a,b):
        result = add(result,mul(conj(x),y))
    return result


def positive(matrix):
    """Exact semidefinite Schur test with positive integer rescalings."""
    while matrix:
        (a,b), *row = matrix[0]
        if b or a<0 or (a==0 and any(z!=ZERO for z in row)):
            return False
        rest = [r[1:] for r in matrix[1:]]
        if a:
            rest = [[sub(scale(a,z),mul(conj(row[i]),row[j])) for j,z in enumerate(r)]
                    for i,r in enumerate(rest)]
        matrix = rest
    return True


def integer_matrix(matrix, n):
    if len(matrix)!=n or any(len(row)!=n for row in matrix):
        raise ValueError("invalid matrix dimensions")
    values = [[tuple(Q(x) for x in z) for z in row] for row in matrix]
    if any(len(z)!=2 for row in values for z in row):
        raise ValueError("complex entries require two rational coordinates")
    den = lcm(*(v.denominator for row in values for z in row for v in z))
    return [[tuple(int(v*den) for v in z) for z in row] for row in values],den


def verify(gates, witness, n):
    d = len(gates[0])
    if len(gates)!=3 or d<2 or type(n)!=int or n<2 or n%2:
        raise ValueError("require three gates and a positive even subdivision count")
    enc = []
    for g in gates:
        m,den = integer_matrix(g,d)
        for i,col in enumerate(zip(*m)):
            for j,other in enumerate(zip(*m)):
                assert inner(col,other) == (den*den*int(i==j),0)
        enc.append(([m[b][a] for a in range(d) for b in range(d)],den))
    for i,(v,_) in enumerate(enc):
        for w,_ in enc[:i]:
            assert inner(v,w)==ZERO
    z,base = integer_matrix(witness,d*d)
    assert all(z[i][j]==conj(z[j][i]) for i in range(d*d) for j in range(d*d))
    tr = Q(sum(z[i][i][0] for i in range(d*d)),base)
    assert tr>=0
    common = lcm(base,*(d*den**2 for _,den in enc))
    matrices = []
    for label in range(3):
        r = [[scale(-common//base,v) for v in row] for row in z]
        for j,(v,den) in enumerate(enc):
            if j==label:
                continue
            factor = common//(d*den**2)
            for a in range(d*d):
                for b in range(d*d):
                    r[a][b] = add(r[a][b],scale(factor,mul(v[a],conj(v[b]))))
        matrices.append(r)
    grid = list(product(range(-n,n+1,2),repeat=2))
    count = 0
    for chart in range(d):
        for tail in product(grid,repeat=d-1):
            x = list(tail)
            x.insert(chart,(n,0))
            terms = [(a,b,mul(conj(u),v)) for a,u in enumerate(x) for b,v in enumerate(x)
                     if u!=ZERO and v!=ZERO]
            for r in matrices:
                mat = [[ZERO]*d for _ in range(d)]
                for a,b,v in terms:
                    for i in range(d):
                        for j in range(d):
                            mat[i][j] = add(mat[i][j],mul(v,r[a*d+i][b*d+j]))
                if not positive(mat):
                    raise ValueError(f"witness fails chart {chart} at {x}")
            count += 1
    correction = Q(4*d*d,3*n*n)
    lower = max(Q(0),tr/3-correction)
    print(f"Verified {count} chart samples; trace {tr}, equal-prior error >= {lower}.")
    return lower


def bell_control(n):
    gates = [[[ONE,ZERO],[ZERO,ONE]],[[ONE,ZERO],[ZERO,(-1,0)]],
             [[ZERO,ONE],[ONE,ZERO]]]
    vectors = [[g[b][a][0] for a in range(2) for b in range(2)] for g in gates]
    z = [[(Q(sum(v[a]*v[b] for v in vectors)-int(a==b),2),0) for b in range(4)]
         for a in range(4)]
    return verify(gates,z,n)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('witness', nargs='?', type=Path)
    args = parser.parse_args()
    if args.witness:
        data = json.loads(args.witness.read_text())
        verify(data['gates'],data['witness'],data['subdivisions'])
    else:
        assert bell_control(8)==Q(1,4)
