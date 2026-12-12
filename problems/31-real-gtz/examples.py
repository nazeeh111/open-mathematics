"""Direct Gram-matrix regression checks independent of the interval programs.

Row i is sqrt(weights[i]) * rows[i]. A common nonsingular column change
does not affect the inertia of six times the selected Gram minus the total.
All arithmetic here is rational. No whitening or eigenvalue routine is used.
"""
from fractions import Fraction as F
from itertools import combinations
from random import Random

ALL = tuple(combinations(range(6), 3))
E = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
u, v = F(5, 8), F(45, 64)
ones = (1, 1, 1)


def det(g):
    (a, b, c), (d, e, f), (g, h, i) = g
    return a*(e*i-f*h) - b*(d*i-f*g) + c*(d*h-e*g)


def gram(rows, weights, subset):
    return [[sum(weights[k]*rows[k][i]*rows[k][j] for k in subset)
             for j in range(3)] for i in range(3)]


def check(rows, weights, expected=None):
    """Compare the weighted Gram criterion and all twenty minor scores."""
    total = gram(rows, weights, range(6))
    assert det(total) > 0
    q = {J: det(gram(rows, weights, J)) for J in ALL}
    assert sum(q.values()) == det(total)
    good, strict = [], []
    for J in ALL:
        selected = gram(rows, weights, J)
        test = [[6*selected[i][j] - total[i][j] for j in range(3)] for i in range(3)]
        d = det(test)
        score = sum((-1)**(3-len(set(J) & set(K))) * 5**len(set(J) & set(K)) * q[K]
                    for K in ALL)
        assert d == score
        diag = [test[i][i] for i in range(3)]
        pairs = [diag[i]*diag[j] - test[i][j]**2 for i, j in combinations(range(3), 2)]
        psd = min(diag + pairs + [d]) >= 0
        if psd:
            good.append(J)
            if d > 0:
                strict.append(J)
        if expected is not None:
            assert psd == (q[J] > 0)
            assert not psd or d == 0
        if not psd:
            a = sum(q[K] for K in ALL if len(set(J) & set(K)) == 2)
            b = sum(q[K] for K in ALL if len(set(J) & set(K)) == 1)
            assert d < 0 or (10*q[J] <= a and 25*q[J] <= b)
    assert good
    if expected is None:
        assert strict
    else:
        assert not strict and len(good) == expected
    return len(good), len(strict)


def main():
    # Columns are rescaled by diag(1,1/b,1/b) in the transpose of B
    # and by diag(1,1,c/b) in C, using the notation in the paper.
    models = [
        ("A", E + [ones]*3, [1]*3 + [F(5, 9)]*3, 10),
        ("B", E + [ones, (0, 1, 1), (0, 1, 1)], [1]*4 + [u]*2, 12),
        ("B transpose", E + [E[0], ones, ones], [1, 1/u, 1/u, 1, 1, 1], 12),
        ("C", E + [ones, ones, (1, 1, 0)], [1, 1, v/u, v, v, u], 13),
    ]
    for label, rows, weights, expected in models:
        n, _ = check(rows, weights, expected)
        print(label, n, "nonsingular triples, all sharp")
        for side in (-1, 1):
            # Approach equality from both sides on a single row.
            w = weights.copy()
            w[0] += F(side, 10**9)
            check(rows, w)
    for rows in (E + [(0, 0, 0)]*3, E*2, E + [ones]*3,
                 [(1, i, i*i) for i in range(-2, 4)]):
        check(rows, [1]*6)
    rng = Random(630)
    for _ in range(100):
        check(E + [tuple(rng.randint(-6, 6) for _ in range(3)) for _ in range(3)], [1]*6)
    print("112 additional frames have a strictly good triple")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    main()
