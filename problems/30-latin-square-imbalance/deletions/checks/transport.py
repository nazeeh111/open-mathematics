"""Exact tests for normalized distances, cuts, and the comparison inequality."""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def latin(n, rng):
    a, b, c = [rng.sample(range(n), n) for _ in range(3)]
    return [[F(2*c[(i+j) % n]+1, 2*n) for j in b] for i in a]


def dist(x, y):
    return sum(abs(a-b) for a, b in zip(x, y))


def kernel(a, b):
    return abs(a-b) - a*(a-1) - b*(b-1) - F(2, 3)


def derivative(x, y, a, b):
    s = 1 if x > y else -1
    d, e = a-x, b-y
    bend = abs(a-b) - abs(x-y) - s*(d-e)
    assert 0 <= bend <= 2*(abs(d)+abs(e))
    assert not bend or abs(x-y) <= abs(d)+abs(e)
    return d*(s-(2*x-1)) + e*(-s-(2*y-1)) + bend - d*d - e*e


def gram(rows):
    # Double centering, with no cuts.
    n = len(rows)
    d = [[dist(x, y) for y in rows] for x in rows]
    means = [sum(row, F(0))/n for row in d]
    avg = sum(means)/n
    return [[(means[i]+means[j]-avg-d[i][j])/2 for j in range(n)] for i in range(n)]


def linear(*pairs):
    return [[sum(t*v for (t, _), v in zip(pairs, cells)) for cells in zip(*rows)]
            for rows in zip(*(a for t, a in pairs))]


def inner(a, b):
    return sum(x*y for r, s in zip(a, b) for x, y in zip(r, s))


def frob(a):
    return inner(a, a)


def movement(x, y, b):
    # Integrate the quadratic change on the exact common grid.
    r, n, N = len(x[0])-len(y[0]), len(y), len(x[0])
    cost = count = 0
    for s in range(n):
        left, right = [list(v) for v in (zip(*x), zip(*y))]
        a, c = left[s], right[s]
        cuts = sorted(set([0, 1, *a, *c]))
        for l, u in zip(cuts, cuts[1:]):
            e = [int(z <= l) - int(w <= l) for z, w in zip(a, c)]
            count += (u-l)*sum(abs(i) for i in e)**2
            cost += (u-l)*sum(e[i]*e[j]*b[i][j] for i in range(n) for j in range(n))
    changes = [abs(a-c) for row, z in zip(x, y) for a, c in zip(row, z)]
    assert count <= sum(2*N*d*d + 2*d for d in changes)
    assert 0 <= cost <= r*count
    return cost


def check(N, r, rng):
    n = N-r
    x, y = latin(N, rng)[:n], latin(n, rng)
    for i, j in combinations(range(n), 2):
        residual = sum(derivative(*v) for v in zip(x[i], x[j], y[i], y[j]))
        lost = sum(kernel(a, b) for a, b in zip(x[i][n:], x[j][n:]))
        change = (dist(y[i], y[j])-F(n+1, 3))-(dist(x[i], x[j])-F(N+1, 3))
        assert change == -lost + residual + F(1, 6*N) - F(1, 6*n)
    h = [[int(i == j)-F(1, n) for i in range(n)] for j in range(n)]
    p, q = gram(y), gram(x)
    b = gram([row[n:] for row in x])
    columns = [gram([[v] for v in col]) for col in list(zip(*x))[n:]]
    assert frob(b) >= sum(map(frob, columns)) >= F(r*(n*n-1)*(2*n*n+7), 180*N*N)
    c = movement(x, y, b)
    trace = sum(b[i][i] for i in range(n))
    assert trace == inner(b, h)
    for t in (F(1, 20), F(1, 3), F(3, 4), F(1)):
        a = (N+1-(1-t)*(n+1))/6
        E = linear((1, q), (t-1, p), (-a, h))
        assert frob(b) <= frob(E) + 2*a*trace + 2*c/t
    return n*(n-1)//2


if __name__ == "__main__":
    gen = Random(35143)
    for n in range(1, 23):
        pure = gram([[F(i, n)] for i in range(n)])
        assert frob(pure) == F((n*n-1)*(2*n*n+7), 180*n*n)
    cases = [check(N, r, gen) for N in range(2, 10) for r in range(1, N)]
    print("column norms, size comparisons, distinct pairs", 22, len(cases), sum(cases))
