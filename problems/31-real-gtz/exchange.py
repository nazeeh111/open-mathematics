"""Optional exact checks for the hand calculation in Section 3.

Run with Python 3 and no packages. Use the actual row triples as labels.
All array comparisons are over integers or rational numbers.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product


# The order is top, entries of X, bottom, then signed cofactors.
top = frozenset(range(3))
labels = [top] + [(top - {j}) | {3+i} for i in range(3) for j in range(3)]
labels += [frozenset(range(6)) - j for j in labels]
indices = range(20)
M = [[(-1)**(3-len(j & k))*5**len(j & k) for k in labels] for j in labels]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def exchanges():
    """Cross-check the counting argument by direct matrix multiplication."""
    assert set(labels) == set(map(frozenset, combinations(range(6), 3)))
    N = [[M[i][j] - 126*(i == j) for j in indices] for i in indices]
    neighbors = [{k for k in labels if len(j & k) == 2} for j in labels]
    for i, j in product(indices, repeat=2):
        d = 3 - len(labels[i] & labels[j])
        assert len(neighbors[i] & neighbors[j]) == (9, 4, 4, 0)[d]
        # N is symmetric. The complement of j is the unique set at distance 3.
        assert dot(N[i], N[j]) == 4212*(d == 0) - 3888*(d == 3) + 1640
    assert 4212 + 3888 == 90**2 and 126 - 90 == 36
    assert Q(10, 3)**2 > 10 and 1140 + 90*Q(10, 3) == 36*40
    print('All 400 common-neighbor counts and entries of (M - 126 I)^2 agree.')


def check(label, r, cost, expected):
    support = {i for i in indices if r[i]}
    scores = [dot(row, r) for row in M]
    assert r[0] == 1 and all(0 <= x <= 1 for x in r)
    assert all(scores[i] == 0 for i in support)
    missing = Counter(scores[i] for i in indices if i not in support)
    assert missing == Counter(expected)
    total = sum(max(0, -v) for v in scores)
    minimum = min(r[i] for i in support)
    assert total == cost and total <= 1140*minimum
    assert 20 - len(support) <= 10 and minimum > Q(9, 25)
    print(label, 'active', len(support), 'minimum', minimum, 'negative sum', total)

    # (g,k,a,b,c,d) means p[g]*p[k] is a signed sum of two products.
    # For a vanishing left side the two model products have equal squares.
    rules = []
    for i, j in product(range(3), repeat=2):
        a, b, c, d = (i+1)%3, (i+2)%3, (j+1)%3, (j+2)%3
        rules.append((11+3*i+j, 0, 1+3*a+c, 1+3*b+d, 1+3*a+d, 1+3*b+c))
    rules += [(4, 2, 1, 5, 19, 0), (7, 2, 1, 8, 16, 0),
              (9, 1, 3, 7, 15, 0), (12, 3, 6, 15, 9, 18),
              (13, 2, 5, 16, 8, 19)]
    covered = {g for g, k, a, b, c, d in rules
               if k in support and r[a]*r[b] == r[c]*r[d] > 0 and not r[g]}
    assert covered == set(indices) - support - {10}
    if label == 'A':
        assert not any(r[i] for i in (15, 16, 18, 19))
    elif label == 'B':
        assert r[15]*r[19] == r[16]*r[18] > 0
    else:
        assert all(r[i] for i in (1, 2, 4, 5, 15))
        assert not any(r[i] for i in (16, 18, 19))
    assert r[1] > Q(9, 25)
    assert 4*40 + 1 <= Q(3, 5)*280 and 280 < 400


def identities():
    # Each polynomial below has degree at most two in any single entry.
    # Interpolation therefore makes the ternary grid an identity test.
    for row in product((-1, 0, 1), repeat=9):
        a, b, c, d, e, f, g, h, i = row
        u, v, w = e*i-f*h, f*g-d*i, d*h-e*g
        y, z, s, t = a*i-c*g, b*g-a*h, c*d-a*f, a*e-b*d
        det = a*u+b*v+c*w
        assert b*d == a*e-t and b*g == a*h+z and a*i == c*g+y
        assert c*v == -f*y-i*s and b*w == -e*z-h*t
        assert a*det == y*t-z*s
    print('Product and determinant identities verified by interpolation.')


def main():
    if not __debug__:
        raise SystemExit('Run without -O to enable all assertions.')
    exchanges()
    b, c = Q(5, 8), Q(45, 64)
    check('A', [1] + [Q(5, 9)]*9 + [0]*10, 360, {24: 1, -40: 9})
    check('B', [1, 1, 1, 1, 0, b, b, 0, b, b, 0, 0, 0, 0, 0, b, b, 0, b, b],
          504, {-90: 4, -36: 4})
    check('C', [1, c, c, b, c, c, b, b, b, 0, 0, b*b, b*b, 0, b*b, b*b, 0, 0, 0, 0],
          441, {Q(-225, 2): 1, Q(-27, 2): 1, Q(-135, 2): 4, -45: 1})
    identities()


if __name__ == '__main__':
    main()
