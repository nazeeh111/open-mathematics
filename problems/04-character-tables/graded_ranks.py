"""Character row rank test for the Lie algebra of strict upper triangular matrices."""
from fractions import Fraction


def rank(rows, p):
    """Gaussian elimination over the prime field, without mutating the input."""
    a = [row[:] for row in rows]
    pivots = 0
    for col in range(len(a[0])):
        pivot = next((i for i in range(pivots, len(a)) if a[i][col] % p), None)
        if pivot is None:
            continue
        a[pivot], a[pivots] = a[pivots], a[pivot]
        inv = pow(a[pivots][col], -1, p)
        for i in range(pivots + 1, len(a)):
            scale = inv * a[i][col] % p
            a[i] = [(x - scale*y) % p for x, y in zip(a[i], a[pivots])]
        pivots += 1
    return pivots


def row_test(n, p, pads):
    units = [(i, j) for i in range(n) for j in range(i+1, n)]
    derived = [k for k, (i, j) in enumerate(units) if j-i >= 2]
    size = len(units) + 2*pads
    form = [[0]*size for _ in range(size)]
    for x, (i, j) in enumerate(units):
        for y, (k, l) in enumerate(units):
            form[x][y] = int(j == k and (i, l) == (0, n-1)) - int(l == i and (k, j) == (0, n-1))
    for x in range(len(units), size, 2):
        form[x][x+1], form[x+1][x] = 1, -1
    restricted = [[row[col] for col in derived] for row in form]
    r = rank(form, p)
    u = rank(restricted, p)
    s = rank([restricted[i] for i in derived], p)
    assert r % 2 == 0
    return r, u, s, Fraction(p**u, p**(r//2))


if __name__ == "__main__":
    for pads, expected in [(0, (14, 12, 10, 11**5)), (5, (24, 12, 10, 1))]:
        result = row_test(9, 11, pads)
        assert result == expected
        print(f"{pads} central pairs: r={result[0]}, u={result[1]}, s={result[2]}, w/b={result[3]}")
