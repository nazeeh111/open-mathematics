"""The phase construction on squares and on rectangular position tables."""
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from latin import audit, latin, prime, prolong, radius


def primitive(h, all_rows=False):
    pts = []
    for u in product(range(h), repeat=2):
        if not all_rows and gcd(*u, h) != 1:
            continue
        if u < tuple(-x % h for x in u):
            pts.append(u)
    return pts


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def grid(x, p, a, h):
    """Delete argument zero in a shifted Williams grid."""
    b = 2 * p * (a % h) // h

    def full(y):
        w = radius(4 * y + 2 * b + 1, 4 * p)
        assert w & 1
        return w // 2
    r = full(x)
    return r - (r > full(0))


@lru_cache(None)
def labels(h):
    pts = primitive(h)
    k = len(pts)
    assert h >= 5 and k % 4 == 0
    units = [a for a in range(h) if gcd(a, h) == 1]
    r = len(units) // 2
    ell = next(t for t in range(2, r + 1) if r % t == 0)
    d = k & -k
    odd = k // d

    def plus(i, j):
        return (i % d ^ j % d) + d * ((i // d + j // d) % odd)

    def eta(i):
        x, y = i % d, 0
        # On the binary part use a 3-cycle matrix and 2 by 2 blocks.
        b = d.bit_length() - 1
        start = 0
        if b % 2:
            z = x % 8
            y = (z << 1) ^ (11 if z >= 4 else 0)
            start = 3
        for l in range(start, b, 2):
            z = x >> l & 3
            y |= ((z << 1) ^ (7 if z >= 2 else 0)) << l
        return y + i - x
    step = 1 if ell == 2 else d * (odd // ell)
    aux = [plus(i, step) for i in range(k)]
    L = [[plus(i, eta(j)) for j in range(k)] for i in range(k)]
    latin(L)
    for order in (list(range(k)), aux):
        assert sorted(L[i][j] for j, i in enumerate(order)) == list(range(k))
    rays = {}
    for u in pts:
        line = min(tuple(a * x % h for x in u) for a in units)
        rays.setdefault(line, []).append(u)
    assert all(len(ray) == r for ray in rays.values())
    flat = [x for ray in rays.values() for x in ray]
    order = [None] * k
    for i in range(k):
        if order[i] is not None:
            continue
        j = i
        for _ in range(ell):
            order[j] = flat.pop()
            j = aux[j]
        assert i == j
    assert all(j != aux[j] and det(order[j], order[aux[j]]) % h == 0 for j in range(k))
    return order, L, aux


def construct(h, p, s=0, rectangle=False):
    assert h >= 3 and p >= 3 and prime(p) and 0 <= 2 * s < p
    assert not s or (h >= 5 and not rectangle)
    if not s:
        vectors = primitive(h)
        rows = primitive(h, rectangle)
        c, k = len(rows), len(vectors)
        L = [[(i + j) % c for j in range(k)] for i in range(c)]
        aux = [-1] * k
    else:
        vectors, L, aux = labels(h)
        rows = vectors
        c = k = len(rows)
    m = p - 1
    Q = [[None] + [grid(x, p, a, h) for x in range(1, p)] for a in range(h)]
    for a in range(h):
        assert sorted(Q[a][1:]) == list(range(m))
        for x in range(1, p):
            assert abs(h * Q[a][x] - 2 * radius(x * h + a * p, p * h)) <= 2 * h
    B = []
    for i, u in enumerate(rows):
        for x in range(1, p):
            r = []
            for j, v in enumerate(vectors):
                w = -x if i == aux[j] else x
                q = Q[det(u, v) % h]
                r.extend(c * q[w * y % p] + L[i][j] for y in range(1, p))
            B.append(r)
    latin(B)
    if s:
        T = []
        for a in range(1, s + 1):
            cells = []
            for j in range(k):
                for y in range(1, p):
                    r = (a - pow(y, -1, p)) % p
                    row = (m * j + r - 1) if r else (m * aux[j] + a - 1)
                    cells.append(row)
                    observed = B[row][m * j + y - 1]
                    assert abs(observed - 2 * k * radius(a * y, p)) <= 5 * k
            T.append(cells)
        B = prolong(B, T)
    return B, [range(i * m, (i + 1) * m) for i in range(c)]


def main():
    count = pairs = 0
    for h, p, s, rect in [
        (3, 3, 0, False), (3, 5, 0, False), (3, 23, 0, False),
        (5, 3, 1, False), (5, 5, 2, False), (5, 7, 3, False),
        (5, 11, 4, False), (7, 3, 1, False), (7, 5, 2, False),
        (8, 3, 1, False), (9, 3, 1, False), (10, 3, 1, False),
        (4, 5, 0, True), (6, 5, 0, True), (9, 3, 0, True),
        (10, 3, 0, True), (12, 3, 0, True), (15, 3, 0, True)
    ]:
        P, groups = construct(h, p, s, rect)
        n, v, e, worst, total, bad = audit(P, groups, p - 1)
        if s == 0:
            c = len(groups)
            signed = 0
            for group in groups:
                for i, j in combinations(group, 2):
                    signed += 3*sum(abs(x-y) for x, y in zip(P[i], P[j])) - v*(n+1)
            assert 2*c*signed == v*n*(n-c)*(c-1)
            assert total >= 2*signed
        assert worst <= 120 * n * (len(groups) + s)
        print("h", h, "p", p, "extra", s, "size", n, v, "3E", worst, "3I", total, "outside", bad if n == v and n%3 == 1 else "-")
        pairs += e
        count += 1
    print("Checked", count, "phase tables and", pairs, "pairs")


if __name__ == "__main__":
    main()
