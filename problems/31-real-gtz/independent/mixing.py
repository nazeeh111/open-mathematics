"""A negative control for convex relaxation of the squared minors."""

from itertools import combinations


def det(u, v, w):
    return sum(
        u[i] * (v[(i+1) % 3] * w[(i+2) % 3] - v[(i+2) % 3] * w[(i+1) % 3])
        for i in range(3)
    )


def labels():
    initial = (0, 1, 2)
    basic = [initial]
    for bottom in range(3, 6):
        for j in initial:
            basic.append(tuple(bottom if k == j else k for k in initial))
    # Signed order on the complementary triples gives the cofactor matrix.
    other = [(3, 4, 5)]
    for bottom in range(3, 6):
        for top in initial:
            other.append(tuple(top if k == bottom else k for k in (3, 4, 5)))
    return basic + other


def main():
    e, f, g, z = (1, 0, 0), (1, 1, 0), (1, 1, 1), (0, 0, 0)
    charts = [(e, z, z), (g, e, e), (g, f, f), (g, g, e), (g, g, g)]
    triples = labels()
    assert {tuple(sorted(t)) for t in triples} == set(combinations(range(6), 3))
    columns = []
    for x in charts:
        assert x[0][0] == 1 and x[0][1] >= x[0][2] >= 0
        assert x[0][1] >= x[1][0] >= x[2][0] >= 0
        v = (e, (0, 1, 0), (0, 0, 1)) + x
        p = [det(v[i], v[j], v[k]) for i, j, k in triples]
        assert max(map(abs, p)) == 1
        columns.append(p)
    assert all(min(row)*max(row) >= 0 for row in zip(*columns))
    q = [sum(t*t for t in row) for row in zip(*columns)]

    def coefficient(j, k):
        r = len(set(j) & set(k))
        return (-1)**(3-r) * 5**r

    def score(y):
        return [sum(coefficient(j, k)*t for k, t in zip(triples, y))
                for j in triples]

    assert all(max(score([t*t for t in p])) > 0 for p in columns)
    assert max(score(q)) == -16
    # A vanishing first cofactor requires equality of these squared products.
    assert q[11] == 0 and q[5]*q[9] != q[6]*q[8]
    print("Five times the average squared minors", q)
    print("Five times the scores", score(q))


if __name__ == "__main__":
    main()
