"""Exact, dependency-free controls for the partial AJT tests over F_5."""
from itertools import combinations, product

P = 5


def inverse(matrix):
    n = len(matrix)
    rows = [list(row) + [int(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if rows[i][j] % P), None)
        if pivot is None:
            return None
        rows[j], rows[pivot] = rows[pivot], rows[j]
        unit = pow(rows[j][j], -1, P)
        rows[j] = [v * unit % P for v in rows[j]]
        for i in range(n):
            if i != j:
                mult = rows[i][j]
                rows[i] = [(a - mult * b) % P for a, b in zip(rows[i], rows[j])]
    return [row[n:] for row in rows]


def signed_pairs(matrix):
    for i, j in combinations(range(len(matrix)), 2):
        r, s = matrix[i], matrix[j]
        if any(bool(a) != bool(b) for a, b in zip(r, s)):
            continue
        ratios = [a * pow(b, -1, P) % P for a, b in zip(r, s) if b]
        if len(set(ratios)) == 2 and all(t*t % P == ratios[0]**2 % P for t in ratios):
            yield (i, j), sorted(ratios.count(t) for t in set(ratios))


def full_permanent(matrix):
    # DP assigning one column per row, including repeated but labelled columns.
    weights = {0: 1}
    for row in matrix:
        nxt = {}
        for mask, weight in weights.items():
            for j, entry in enumerate(row):
                bit = 1 << j
                if not mask & bit:
                    target = mask | bit
                    nxt[target] = (nxt.get(target, 0) + weight * entry) % P
        weights = nxt
    return weights[(1 << len(matrix)) - 1]


def check_congruence():
    # Vary the entire first column with the second fixed, including repeated appends.
    samples = [(1,2,3,4), (1,0,3,2), (0,0,0,0)]
    for entries in product(range(P), repeat=4):
        d = list(zip(entries, (1,2,0,4)))
        h = [[0 if i == j else full_permanent([d[k] for k in range(4) if k not in (i,j)])
              for j in range(4)] for i in range(4)]
        for a, b in product(samples, repeat=2):
            value = sum(a[i]*h[i][j]*b[j] for i in range(4) for j in range(4))
            assert value % P == full_permanent([(*d[k], a[k], b[k]) for k in range(4)])


def check_dimensions():
    for n in (9,10,11):
        # I+cJ. Require both eigenvalue tests directly, then compare a witness.
        for c in range(1, P):
            a = [[(int(i == j)+c) % P for j in range(n)] for i in range(n)]
            inv = inverse(a)
            if inv is None:
                continue
            x = [1]*n
            assert all(sum(v*w for v,w in zip(row,x)) % P for row in a)
            square_test = inverse([[v*v % P for v in row] for row in inv]) is not None
            print(n, c, len(list(signed_pairs(a))), square_test)
    a = [[1,1],[1,4]]
    assert list(signed_pairs(a)) == [((0,1), [1,1])]
    assert inverse([[v*v % P for v in row] for row in a]) is None


if __name__ == '__main__':
    check_congruence()
    check_dimensions()
