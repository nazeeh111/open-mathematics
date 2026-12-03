"""Intersect each cross-slot product space with the 104-dimensional paired span."""
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json
from itertools import combinations, combinations_with_replacement, product
from math import gcd
from laurent import load
from paired_space import insert


def primitive(row):
    divisor = 0
    for x in row.values():
        divisor = gcd(divisor,x)
    if divisor > 1:
        return {i:x//divisor for i,x in row.items()}
    return row


def reduce_row(row,basis):
    for i in sorted(basis):
        if i in row:
            a,b = row[i],basis[i][i]
            d = gcd(a,b)
            a,b = a//d,b//d
            row = {k:b*x for k,x in row.items()}
            for k,y in basis[i].items():
                value = row.get(k,0)-a*y
                if value:
                    row[k] = value
                else:
                    row.pop(k,None)
            row = primitive(row)
    return row


def dyad(b,c):
    return {16*i+j:x*y for i,x in enumerate(b) if x for j,y in enumerate(c) if y}


def add(row,basis):
    row = reduce_row(row,basis)
    if row:
        basis[min(row)] = row


def reduce_row_with_coordinate(b,c,basis,coordinate):
    row = dyad(b,c)
    row[coordinate] = 1
    return reduce_row(row,basis)


def polynomial_on_space(rows, value):
    # Diagonal and polarized mixed coefficients of a quadratic polynomial.
    diag = [value(row) for row in rows]
    result = []
    for a,b in combinations_with_replacement(range(len(rows)),2):
        if a == b:
            result.append(diag[a])
        else:
            both = {i:rows[a].get(i,0)+rows[b].get(i,0) for i in rows[a].keys()|rows[b].keys()}
            result.append(value(both)-diag[a]-diag[b])
    return result


def det(row):
    return row.get(304,0)*row.get(307,0)-row.get(305,0)*row.get(306,0)


def multiple(polynomial, reference):
    k = next((i for i,x in enumerate(reference) if x),None)
    if k is None:
        return not any(polynomial)
    return all(x*reference[k]==y*polynomial[k] for x,y in zip(polynomial,reference))


def main():
    terms = load()
    baseline = json.loads((Path(__file__).resolve().parents[1]/'baseline48.json').read_text())
    for (u,_,_),term in zip(terms,baseline,strict=True):
        a = u[0]
        b = list(map(Fraction,term[0]))
        pivot = next(i for i,x in enumerate(a) if x)
        assert b[pivot] and all(x*b[pivot]==y*a[pivot] for x,y in zip(a,b))
    basis = {}
    constants = []
    for r,(_,v,w) in enumerate(terms):
        for (i,b),(j,c) in product(v.items(),w.items()):
            row = dyad(b,c)
            if (i,j)==(0,0):
                row[256+r] = 1
                constants.append(row)
            else:
                add(row,basis)
    assert len(basis)==56
    for row in constants:
        add(row,basis)
    assert len(basis)==104 and max(basis)<256
    hist = Counter()
    coupled = set()
    witnesses = set()
    for t in terms:
        for f in t[1:]:
            independent = {}
            assert len(f)<=2 and all(insert(v,independent) for v in f.values())
    for i,j in product(range(48),repeat=2):
        small = {}
        bvec=list(terms[i][1].values())
        cvec=list(terms[j][2].values())
        for bi,b in enumerate(bvec):
            for ci,c in enumerate(cvec):
                row = reduce_row_with_coordinate(b,c,basis,304+2*bi+ci)
                add(row,small)
        images = [r for k,r in small.items() if k>=256]
        support = sorted({k-255 for r in images for k in r if k<304})
        hist[len(support)] += 1
        if len(support)>1:
            determinant = polynomial_on_space(images,det)
            for left,right in combinations(support,2):
                def both_coordinates(row):
                    return row.get(255+left,0)*row.get(255+right,0)
                mix = polynomial_on_space(images,both_coordinates)
                if not multiple(mix,determinant):
                    coupled.add((left,right))
                    if any(det(row)==0 and both_coordinates(row) for row in images):
                        witnesses.add((left,right))
        if i==j:
            assert support == [i+1]
    assert coupled == witnesses == {(2,40),(27,47)}
    assert len({r for pair in coupled for r in pair})==2*len(coupled)
    for left,right in coupled:
        basis = {}
        assert all(insert(terms[r-1][0][0],basis) for r in (left,right))
    print('Pairs by number of supported coordinates before imposing rank one:',sorted(hist.items()))
    print('Label pairs jointly attainable by a rank-one matrix:',sorted(coupled))
    print('44 singleton blocks and two rank-two blocks require at least 48 terms in D.')


if __name__=='__main__':
    main()
