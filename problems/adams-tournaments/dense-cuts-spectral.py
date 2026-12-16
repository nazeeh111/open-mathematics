"""Exact check of the single-edge trace formula with a nonconstant diagonal."""
from fractions import Fraction as Q

n = 7
indices = range(n)
arcs = {(i, (i+j) % n) for i in indices for j in (1, 2, 3)}
for e in ((0, 2), (2, 4), (4, 0)):
    arcs.remove(e)
    arcs.add(e[::-1])
assert all(sum(a == i for a, b in arcs) == 3 for i in indices)


def matrix(f):
    return [[f(i, j) for j in indices] for i in indices]


def add(a, b, c=1):
    return matrix(lambda i, j: a[i][j]+c*b[i][j])


def mul(a, b):
    return matrix(lambda i, j: sum(a[i][k]*b[k][j] for k in indices))


def tr(a):
    return sum(a[i][i] for i in indices)


def trans(a):
    return matrix(lambda i, j: a[j][i])


def times(a, v):
    return [sum(x*y for x, y in zip(row, v)) for row in a]


I = matrix(lambda i, j: Q(i == j))
J = matrix(lambda i, j: Q(1, n))
K = matrix(lambda i, j: Q(int((i, j) in arcs)-int((j, i) in arcs), n))


def inv(a):
    b = [a[i]+I[i] for i in indices]
    for j in indices:
        t = next(i for i in range(j, n) if b[i][j])
        b[j], b[t] = b[t], b[j]
        b[j] = [x/b[j][j] for x in b[j]]
        for i in indices:
            if i != j:
                b[i] = [x-b[i][j]*y for x, y in zip(b[i], b[j])]
    result = [row[n:] for row in b]
    assert mul(a, result) == I
    return result


for t in (Q(1, 3), Q(2, 3), Q(1)):
    B = matrix(lambda i, j: t*K[i][j])
    D = add(J, B)
    square = mul(B, B)
    resolvent = inv(add(I, square))
    A = mul(B, inv(add(I, mul(square, square), -1)))
    v = [-2*x[i] for i, x in enumerate(mul(B, A))]
    xi = times(B, times(resolvent, v))
    outcomes = []
    for a, b in sorted(arcs):
        E = matrix(lambda i, j: t*Q(int((i, j)==(a, b))-int((j, i)==(a, b)), n))
        p = times(resolvent, list(map(sum, E)))
        bp = times(B, p)
        x = [-s-u for s, u in zip(p, bp)]
        y = [s-u for s, u in zip(p, bp)]
        W = matrix(lambda i, j: E[i][j]+D[i][j]*(x[i]+y[j]))
        assert all(sum(row) == 0 for row in W+trans(W))
        direct = -tr(mul(inv(add(I, B, -1)), W))
        direct += tr(mul(inv(add(I, mul(trans(B), B), -1)), mul(trans(B), W)))
        compact = t*(4*A[a][b]+2*(xi[a]-xi[b]))/n
        assert compact == direct
        assert compact >= Q(244, 325)*t*t/(n*n)
        outcomes.append(direct)
    print('parameter', t, 'arcs', len(outcomes), 'minimum', min(outcomes), 'maximum', max(outcomes))
assert xi[0]-xi[1] == Q(12607, 2980692)
print('xi[0] - xi[1]', xi[0]-xi[1])
