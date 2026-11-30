"""Exact standard-library checks for common-flag.md."""
from fractions import Fraction as Q


def determinant(matrix):
    a = [[Q(x) for x in row] for row in matrix]
    value = Q(1)
    for j in range(len(a)):
        k = next((k for k in range(j, len(a)) if a[k][j]), None)
        if k is None:
            return Q(0)
        if k != j:
            a[j], a[k] = a[k], a[j]
            value = -value
        pivot = a[j][j]
        value *= pivot
        for k in range(j+1, len(a)):
            factor = a[k][j]/pivot
            a[k] = [x-factor*y for x, y in zip(a[k], a[j])]
    return value


def inverse(matrix):
    n = len(matrix)
    a = [[Q(x) for x in row]+[Q(i == j) for j in range(n)]
         for i, row in enumerate(matrix)]
    for j in range(n):
        k = next(k for k in range(j, n) if a[k][j])
        a[j], a[k] = a[k], a[j]
        pivot = a[j][j]
        a[j] = [x/pivot for x in a[j]]
        for k in range(n):
            if k != j:
                factor = a[k][j]
                a[k] = [x-factor*y for x, y in zip(a[k], a[j])]
    return [row[n:] for row in a]


def product(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def transpose(a):
    return list(map(list, zip(*a)))


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def add(a, b):
    return [[x+y for x, y in zip(row, other)] for row, other in zip(a, b)]


def scale(c, a):
    return [[c*x for x in row] for row in a]


def check_incidence():
    matrices = (
        ((1,1,0,-2),(1,-1,-1,-1),(0,2,-1,1),(0,0,0,-2)),
        ((1,2,2,1),(0,-1,1,0),(0,2,1,-2),(0,-2,-1,-2)),
        ((1,0,1,2),(0,-2,1,0),(0,2,-2,1),(0,2,-2,-1)),
    )
    assert [determinant(a) for a in matrices] == [-8,12,-4]
    jacobian = []
    for a in matrices:
        inv = inverse(a)
        assert a[2][0] == a[3][0] == 0
        assert inv[3][0] == inv[3][1] == 0
        for k in range(2):
            row = [Q(0)]*9
            row[:3] = map(Q, a[k+2][1:])
            row[5+2*k], row[6+2*k] = -Q(a[0][0]), -Q(a[1][0])
            jacobian.append(row)
        row = [Q(0)]*9
        row[2] = -inv[0][1]
        row[3], row[4] = inv[1][1], inv[2][1]
        row[6], row[8] = inv[3][2], inv[3][3]
        jacobian.append(row)
    assert determinant(jacobian) == Q(9,2)
    scaled = [row[:] for row in jacobian]
    for index, factor in ((2,4),(5,12),(8,2)):
        scaled[index] = [factor*x for x in scaled[index]]
    assert all(x.denominator == 1 for row in scaled for x in row)
    assert determinant(scaled) == 432
    print('Verified the incidence point and Jacobian determinant 9/2.')


def check_measurement_example():
    identity = [[Q(i == j) for j in range(4)] for i in range(4)]
    # I, Z tensor I, X tensor I; x=e0, y=e1, S=span(e0,e2).
    w = [[Q((1 if i < 2 else -1) if i == j else 0) for j in range(4)] for i in range(4)]
    v = [[Q(j == (i+2) % 4) for j in range(4)] for i in range(4)]
    enc = (identity, w, v)
    k = [[Q(0) for _ in range(4)] for _ in range(4)]
    k[0][1] = k[1][0] = 1
    # B=diag(1,-1,1,-1) is traceless, block diagonal on S+Sperp,
    # and orthogonal to every relative encoding. Endpoints are t=+/-1.
    b = [[Q((1 if i % 2 == 0 else -1) if i == j else 0) for j in range(4)] for i in range(4)]
    alice = [scale(Q(1,2), add(identity, scale(sign,k))) for sign in (-1,1)]
    bob = [scale(Q(1,2), add(identity, scale(sign,b))) for sign in (-1,1)]
    assert add(*alice) == add(*bob) == identity
    for e in alice:
        assert trace(e) == 2 and determinant(e) == 0
        # Its nonzero eigenvalues are 1,1/2,1/2: rank is exactly three.
        assert any(determinant([[e[i][j] for j in subset] for i in subset]) != 0
                   for subset in ((0,2,3),(1,2,3)))
        for f in bob:
            assert trace(f) == 2 and product(f,f) == f
            for i in range(3):
                for j in range(3):
                    overlap = trace(product(product(product(e,transpose(enc[i])),f),enc[j]))/4
                    assert overlap == (Q(1,4) if i == j else 0)
    print('Verified simultaneous binary effects, orthogonality, and label-independent joint probabilities.')


if __name__ == '__main__':
    check_incidence()
    check_measurement_example()
