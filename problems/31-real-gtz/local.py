"""Rational checks for the three local estimates. Python 3, standard library."""
from fractions import Fraction as Q

triples = [frozenset((0, 1, 2))]
for i in range(3):
    for j in range(3):
        triples.append((triples[0] - {j}) | {3 + i})
triples += [frozenset(range(6)) - t for t in triples]
assert len(set(triples)) == 20

M = [[(-1) ** (3 - len(t & u)) * 5 ** len(t & u) for u in triples]
     for t in triples]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def mv(x):
    return [dot(row, x) for row in M]


def inverse(a):
    """Gauss-Jordan elimination over Q."""
    n = len(a)
    rows = [[Q(x) for x in row] + [Q(i == j) for j in range(n)]
            for i, row in enumerate(a)]
    for j in range(n):
        pivot = rows[j][j]
        assert pivot
        rows[j] = [x / pivot for x in rows[j]]
        for i in range(n):
            if i != j:
                rows[i] = [x - rows[i][j] * y for x, y in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def check(label, vector):
    r = list(map(Q, vector))
    f = [i for i in range(20) if r[i] > 0]
    g = [i for i in range(20) if r[i] == 0]
    assert r[0] == 1 and min(r[i] for i in f) > Q(9, 25)
    assert all(mv(r)[i] == 0 for i in f)
    h = inverse([[M[i][j] for j in f[1:]] for i in f[1:]])
    worst = []
    for sign in (1, -1):
        bounds = []
        for i, row in zip(f[1:], h):
            y = [Q(0)] * 20
            for j, x in zip(f[1:], row):
                y[j] = sign * x
            offset = min(y[j] / r[j] for j in f)
            w = [x - offset * a for x, a in zip(y, r)]
            z = mv(w)
            # Check the rational dual witness directly, independently of how
            # elimination found it.
            assert min(w) >= 0 and all(w[j] == 0 for j in g)
            assert all(z[j] == sign * ((i == j) - r[i] * (j == 0)) for j in f)
            bounds.append(sum(max(0, -z[j]) for j in g))
        worst.append(max(bounds))
    assert max(worst) <= 11
    print(label, len(f), *worst)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O. Assertions are the certificate checks.")
    b, c = Q(5, 8), Q(45, 64)
    check("A", [1] + [Q(5, 9)] * 9 + [0] * 10)
    check("B", [1, 1, 1, 1, 0, b, b, 0, b, b, 0, 0, 0, 0, 0, b, b, 0, b, b])
    check("C", [1, c, c, b, c, c, b, b, b, 0, 0, b*b, b*b, 0, b*b, b*b, 0, 0, 0, 0])
