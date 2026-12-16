"""Construct the deterministic enlarged position tables and check their Latin property.

Usage: python3 orders.py
       python3 orders.py 101 24 5
The parameters are a prime, the number of added labels, and the block width.
Large-order estimates are proved in the paper. This is an exact, finite audit.
"""
from fractions import Fraction
from math import isqrt
import sys


def prime(q):
    return q >= 2 and all(q % i for i in range(2, isqrt(q) + 1))


def matching(adj):
    """A perfect matching of a nonempty regular bipartite graph, by augmentations."""
    p = len(adj)
    left, right = [-1] * p, [-1] * p
    for root in range(p):
        via = [-1] * p
        chain = [root]
        for x in chain:
            for y in sorted(adj[x]):
                if via[y] >= 0:
                    continue
                via[y] = x
                if right[y] == -1:
                    while y != -1:
                        u = via[y]
                        right[y], left[u], y = u, y, left[u]
                    break
                chain.append(right[y])
            else:
                continue
            break
        else:
            raise ValueError("No augmenting path")
    return left


def routes(p, k, width):
    """Return the k permutations pi of F_p and the count of structured ones."""
    assert prime(p) and prime(width) and p > width**2 and 3 <= k < p
    count, longer = divmod(p, width)
    lengths = [width + 1] * longer + [width] * (count - longer)
    table = []
    for q in range(1, (k - width) // (width + 1) + 1):
        step = q * (width + 1)
        slope = 1 + (q - 1) % (width - 1)
        for i in range(width):
            row, start = [], 0
            for length in lengths:
                u = slope if length == width else 1
                row.extend((start + step + (u * v + i) % length) % p for v in range(length))
                start += length
            table.append(row)
    structured = len(table)
    adj = [{(x + j) % p for j in range(1, k + 1)} for x in range(p)]
    for row in table:
        assert sorted(row) == list(range(p))
        for x, y in enumerate(row):
            adj[x].remove(y)
    for _ in range(k - structured):
        row = matching(adj)
        for x, y in enumerate(row):
            adj[x].remove(y)
        table.append(row)
    assert not any(adj)
    assert all(sorted(row) == list(range(p)) for row in table)
    return table, structured


def idempotent(k):
    """For even k prolong the odd midpoint square on the next diagonal."""
    size = k if k % 2 else k - 1
    half = (size + 1) // 2
    q = [[(i + j) * half % size for j in range(size)] for i in range(size)]
    if k != size:
        q.append([size] * k)
        for i in range(size):
            j = (i + 1) % size
            q[i].append(q[i][j])
            q[size][j] = q[i][j]
            q[i][j] = size
    assert all(q[i][i] == i for i in range(k))
    latin(q)
    return q


def latin(table):
    n = len(table)
    want = set(range(n))
    assert all(len(row) == n and set(row) == want for row in table)
    assert all(set(col) == want for col in zip(*table))


def enlarged(p, k, width):
    """Each output entry is the actual zero-based column of a symbol."""
    perms, count = routes(p, k, width)
    m, n, scale = p - 1, p - 1 + k, p // width
    # The factor pk clears all denominators in the two grids of ordinates.
    old = [(2 * min(y, p-y) * k, y) for y in range(1, p)]
    new = [(j * p, p+j) for j in range(1, k+1)]
    rank = {label: i for i, (_, label) in enumerate(sorted(old + new))}
    b = [row[0] for row in perms]
    e = [p - row.index(0) for row in perms]
    assert sorted(e) == sorted(b) == list(range(1, k+1))
    q = idempotent(k)
    layout = [[-1] * n for _ in range(n)]
    for r in range(1, p):
        for x in range(1, p):
            y = scale * r * x % p
            j = (r - 1) * x % p
            if 1 <= j <= k:
                layout[r-1][m+j-1] = rank[y]
                y = p+j
            layout[r-1][x-1] = rank[y]
    for i, route in enumerate(perms):
        for x in range(1, p):
            y = scale * route[x] % p
            layout[m+i][x-1] = rank[y or p+e[i]]
        layout[0][m+b[i]-1] = rank[p+e[i]]
        for h in range(k):
            label = scale * b[i] % p if i == h else p + e[q[i][h]]
            layout[m+i][m+b[h]-1] = rank[label]
    latin(layout)
    return layout, count


def as_square(table):
    """Invert each position row to produce the Latin square itself."""
    square = []
    for row in table:
        inverse = [-1] * len(row)
        for symbol, column in enumerate(row):
            inverse[column] = symbol
        square.append(inverse)
    latin(square)
    return square


def distances(table):
    """Independently compare the columns at which matching symbols occur."""
    n = len(table)
    total = 0
    for r, row in enumerate(table):
        row_sum = 0
        for t, other in enumerate(table):
            d = sum(abs(v-w) for v, w in zip(row, other))
            assert d % 2 == 0
            row_sum += d
            if r < t:
                total += abs(3*d-n*(n+1))
        assert 3 * row_sum == n**3-n
    return Fraction(total, 3)


def audit(p, k, width, full):
    table, count = enlarged(p, k, width)
    square = as_square(table)
    assert as_square(square) == table
    result = distances(table) if full else "Latin checks only"
    print(f"p={p} k={k} width={width} n={len(table)} structured={count}  {result}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without Python optimization so that checks are active.")
    if len(sys.argv) == 4:
        audit(*map(int, sys.argv[1:]), True)
    elif len(sys.argv) == 1:
        for p, k, w in [(5,3,2), (7,5,2), (11,6,2), (13,10,3), (17,8,3),
                        (23,13,3), (29,18,5), (41,27,5), (47,31,5),
                        (59,42,7), (67,47,5), (101,24,5), (127,80,7),
                        (241,95,11), (503,125,13)]:
            audit(p, k, w, p <= 101)
    else:
        raise SystemExit(__doc__)
