"""Exact nine-root and forward PPT exclusion replay for the strict chart."""
from fractions import Fraction as Q
from itertools import combinations
from math import ceil, isqrt
from pathlib import Path
import json
import sys

HERE = Path(__file__).resolve().parent
CHART = HERE.parent
sys.path.insert(0, str(CHART))
from check_joint import (
    ZERO, ONE, Interval, interval, preconditioner, contraction_bound,
    displacement_bound,
)
from check_projective import positive_definite, hull_round
from instance import add, mul, scale, conjugate, adjoint, matrix_product, encodings

I = (interval(0), interval(1))
PAULI = (
    ((ONE, ZERO), (ZERO, ONE)),
    ((ZERO, ONE), (ONE, ZERO)),
    ((ZERO, scale(-1,I)), (I, ZERO)),
    ((ONE, ZERO), (ZERO, scale(-1,ONE))),
)


def csum(entries):
    return sum((z[0] for z in entries), interval(0)), sum(
        (z[1] for z in entries), interval(0))


def product(a, b):
    return tuple(tuple(tuple(hull_round(v) for v in z) for z in row)
                 for row in matrix_product(a, b, zero=ZERO))


def kron(a, b):
    return tuple(tuple(mul(x,y) for x in row for y in subrow)
                 for row in a for subrow in b)


def identity(n):
    return tuple(tuple(ONE if i == j else ZERO for j in range(n)) for i in range(n))


BASIS = tuple(tuple(kron(a,b) for b in PAULI[1:]) for a in PAULI)


def coefficients(gates):
    rows = []
    for i,j in combinations(range(3),2):
        R = product(adjoint(gates[i]),gates[j])
        rows.append(tuple(tuple(csum([mul(B[k][l], R[l][k])
                                      for k in range(4) for l in range(4)])
                                for B in group) for group in BASIS))
    return tuple(tuple(tuple(x[component] for x in group) for group in row)
                 for component in range(2) for row in rows)


def pad(x, j):
    row = list(x)
    row.insert(j, ONE)
    return tuple(row)


def dot(a,b):
    return csum([mul(x,y) for x,y in zip(a,b)])


def evaluate(C, x, pivots):
    ki,bi = pivots
    a = x[:3]
    k,b = pad(x[3:5],ki),pad(x[5:],bi)
    f, jac = [], []
    for row in C:
        m,N = row[0],row[1:]
        Nk = [csum([scale(N[i][j],k[i]) for i in range(3)]) for j in range(3)]
        Nb = [csum([scale(N[i][j],b[j]) for j in range(3)]) for i in range(3)]
        f.append(add(csum([scale(y,z) for y,z in zip(m,a)]),dot(Nk,b)))
        jac.append([(y,interval(0)) for y in m]
                   + [Nb[i] for i in range(3) if i != ki]
                   + [Nk[j] for j in range(3) if j != bi])
    f.append(dot(a,b))
    jac.append(list(b) + [ZERO,ZERO] + [a[j] for j in range(3) if j != bi])
    return f,jac


def certify(C, entry):
    source = entry["center"]
    real = len(source) == 7
    if real:
        source = source+[0]*7
    x = [Q(t,10**14) for t in source]
    radius = Q(1,10**8)

    def box(r):
        return tuple((interval(x[i],r),interval(x[i+7],r)) for i in range(7))

    f,J = evaluate(C,box(0),entry["pivots"])
    _,K = evaluate(C,box(radius),entry["pivots"])

    def realify(matrix):
        return [[z[0] for z in row]+[-z[1] for z in row] for row in matrix] + [
            [z[1] for z in row]+[z[0] for z in row] for row in matrix]

    scale_inv = 10**12
    inv = preconditioner(realify(J),scale_inv)
    q = contraction_bound(inv,scale_inv,realify(K))
    d = displacement_bound(inv,scale_inv,[z[0] for z in f]+[z[1] for z in f])
    assert d+q*radius < radius
    t = Q(ceil(d/(1-q)*10**15),10**15)
    X = box(t)
    if real:
        X = tuple((v,interval(0)) for v,_ in X)
    else:
        assert any(not y.lo <= 0 <= y.hi for _,y in X)
    i,j = entry["pivots"]
    return X[:3],pad(X[3:5],i),pad(X[5:],j)


def separate(k,b):
    for i,j in combinations(range(3),2):
        d = add(mul(k[i],b[j]),scale(-1,mul(k[j],b[i])))
        if any(not x.lo <= 0 <= x.hi for x in d):
            return True
    return False


def normalizing_inverse(a,k,b):
    n = sum(x[0]*x[0] for x in a)+sum(x[0]*x[0] for x in k)*sum(x[0]*x[0] for x in b)
    unit=10**20
    lo=isqrt(int(n.lo*unit**2))
    hi=isqrt(int(n.hi*unit**2))+1
    return Interval(Q(unit,hi),Q(unit,lo))


def projection(data):
    a,k,b=data
    J = tuple(tuple(csum(
        [scale(a[t][0],BASIS[0][t][i][j]) for t in range(3)]
        + [scale(k[c][0]*b[t][0],BASIS[c+1][t][i][j])
           for c in range(3) for t in range(3)])
        for j in range(4)) for i in range(4))
    coef=Q(1,2)*normalizing_inverse(a,k,b)
    return tuple(tuple(add(scale(Q(1,2),identity(4)[i][j]),scale(-coef,J[i][j]))
                       for j in range(4)) for i in range(4))


def matrix_sum(*matrices):
    return tuple(tuple(csum(list(entries)) for entries in zip(*rows))
                 for rows in zip(*matrices))


def matrix_scale(c,A):
    return tuple(tuple(scale(c,z) for z in row) for row in A)


def pt(A):
    return tuple(tuple(A[4*(j//4)+i%4][4*(i//4)+j%4] for j in range(16))
                 for i in range(16))


def ppt_certificate(gates, P, encoded):
    entries=[(interval(Q(x,10**10)),interval(Q(y,10**10)))
             for x,y in zip(encoded[:1536],encoded[1536:])]
    assert len(entries)==1536
    blocks = tuple(tuple(tuple(entries[t*256+16*i+j] for j in range(16))
                         for i in range(16)) for t in range(6))
    blocks = [matrix_scale(Q(1,2),matrix_sum(D,adjoint(D))) for D in blocks]
    vectors = [sum(zip(*product(U,P)),()) for U in gates]
    labels = [tuple(tuple(scale(Q(1,2),mul(x,conjugate(y))) for y in v) for x in v)
              for v in vectors]
    pc=tuple(tuple(conjugate(x) for x in row) for row in P)
    R=matrix_sum(kron(pc,identity(4)),matrix_scale(-1,matrix_sum(*labels)))
    origin = [matrix_sum(L,matrix_scale(Q(1,3),R)) for L in labels]
    restricted = [product(R,product(matrix_scale(Q(1,2),matrix_sum(D,pt(E))),R))
                  for D,E in zip(blocks[:3],blocks[3:])]
    average = matrix_scale(Q(1,3),matrix_sum(*restricted))
    tangent = [matrix_sum(C,matrix_scale(-1,average)) for C in restricted]
    normal = [matrix_sum(D,matrix_scale(-1,T)) for D,T in
              zip(blocks,tangent+[pt(T) for T in tangent])]
    offset = matrix_scale(Q(1,10**4),identity(16))
    normal = [matrix_sum(D,offset) for D in normal]

    for D in normal:
        rows = [[z[0] for z in row]+[-z[1] for z in row] for row in D] + [
            [z[1] for z in row]+[z[0] for z in row] for row in D]
        assert positive_definite(rows)
    value=sum(mul(conjugate(x),y)[0]
              for D,L in zip(normal,origin+[pt(L) for L in origin])
              for row,lrow in zip(D,L) for x,y in zip(row,lrow))
    assert value.hi < 0
    return -value.hi


def main():
    if not __debug__:
        raise RuntimeError("verification requires assertions")
    bare, error = encodings()
    gates = tuple(tuple(tuple(tuple(interval(x,error) for x in z) for z in row)
                       for row in U) for U in bare)
    C=coefficients(gates)
    # A strictly positive least-singular-value test on the a-coefficient block.
    assert positive_definite([[sum(row[0][i]*row[0][j] for row in C) for j in range(3)]
                              for i in range(3)])
    records=json.loads((HERE/"seed.json").read_text())
    roots=[certify(C,record) for record in records]
    assert len(roots)==9
    assert all(separate(k,l) or separate(b,m) for (_,k,b),(_,l,m) in combinations(roots,2))
    print("Certified nine simple isolated projective roots.",flush=True)
    margins=[]
    for root,record in zip(roots,records):
        if len(record["center"])==7:
            margin=ppt_certificate(gates,projection(root),record["dual"])
            margins.append(margin)
            print("PPT separator",float(margin),flush=True)
    assert len(margins)==5
    print("Certified PPT-infeasibility for at least one branch of every forward controlled split.")


if __name__=="__main__":
    main()
