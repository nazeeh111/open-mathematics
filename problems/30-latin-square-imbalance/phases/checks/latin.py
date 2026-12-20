"""Common checks. Only the Python standard library is used."""
from itertools import combinations
from math import isqrt


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def radius(a, p):
    return min(a % p, (-a) % p)


def latin(table):
    n, v = len(table), len(table[0])
    ranks = set(range(n))
    assert all(len(row) == v and len(set(row)) == v for row in table)
    assert all(set(col) == ranks for col in zip(*table))
    if n == v:
        # Recover the source square from the position table and check it.
        L = [[0] * n for _ in table]
        for i, row in enumerate(table):
            for s, value in enumerate(row):
                L[i][value] = s
        assert all(set(row) == ranks for row in L)
        assert all(set(col) == ranks for col in zip(*L))
        for i in range(n):
            assert all(L[i][table[i][s]] == s for s in ranks)


def prolong(table, transversals):
    """Each transversal gives an old row index at every old symbol."""
    latin(table)
    base, s = len(table), len(transversals)
    assert len(table[0]) == base
    P = [list(r) + [None] * s for r in table]
    P += [[None] * (base + s) for _ in range(s)]
    cells = set()
    for t, rows in enumerate(transversals):
        assert sorted(rows) == list(range(base))
        assert sorted(table[i][j] for j, i in enumerate(rows)) == list(range(base))
        for j, i in enumerate(rows):
            assert (i, j) not in cells
            cells.add((i, j))
            P[i][j] = base + t
            P[base + t][j] = P[i][base + t] = table[i][j]
        for j in range(s):
            P[base + t][base + j] = base + (t + j) % s
    latin(P)
    return P


def audit(P, groups, m):
    """Recompute D on every unordered pair. Return triple error units."""
    latin(P)
    n, v = len(P), len(P[0])
    distances = [[0] * n for _ in P]
    total, worst, bad, edges = 0, 0, 0, 0
    for i, j in combinations(range(n), 2):
        d = sum(abs(x - y) for x, y in zip(P[i], P[j]))
        distances[i][j] = distances[j][i] = d
        error = 3 * d - v * (n + 1)
        total += abs(error)
        worst = max(worst, abs(error))
        edges += 1
        if n == v:
            assert d % 2 == 0
            bad += n % 3 == 1 and error not in (-2, 4)
    assert 3 * sum(map(sum, distances)) == v * (n * n - 1) * n
    if n == v:
        assert all(3 * sum(row) == n * (n * n - 1) for row in distances)
        if n % 3 == 1:
            assert (3 * total == 4 * n * (n - 1)) == (bad == 0)
    # Exact within-group identity, by a second computation through prefix counts.
    for group in groups:
        assert len(group) == m
        weight = sum(distances[i][j] for i, j in combinations(group, 2))
        variance = bias = 0
        for col in zip(*(P[i] for i in group)):
            prefix, count = set(col), 0
            for r in range(n):
                a = n * count - m * r
                variance += a * a
                bias += a * (n - 2 * r)
                count += r in prefix
        assert (6 * n * n * weight == v * m * m * n * (n * n - 1)
                + 6 * m * bias - 6 * variance)
        if n == v:
            assert bias == 0
    return n, v, edges, worst, total, bad


if __name__ == "__main__":
    assert audit([[0]], [[0]], 1) == (1, 1, 0, 0, 0, 0)
    P = [[(i + j) % 3 for j in range(3)] for i in range(3)]
    assert prolong(P, []) == P
    for count in (1, 2, 3):
        T = [[(j + a) % 3 for j in range(3)] for a in range(count)]
        Q = prolong(P, T)
        audit(Q, [range(3)], 3)
    try:
        prolong(P, [T[0], T[0]])
    except AssertionError:
        pass
    else:
        raise AssertionError("accepted overlapping transversals")
    print("Latin check, orders 1 and 3-6, and overlap rejection verified")
