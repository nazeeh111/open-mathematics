"""Exact ordinary-distance and cut checks, including all squares of order four."""
from collections import Counter
from itertools import combinations, permutations, product
from math import cos, pi, sin, sqrt


def rotations(P):
    n = len(P)
    R = range(n)
    target = sorted(R)
    assert n % 3 == 1
    assert all(sorted(row) == target for row in P)
    assert all(sorted(col) == target for col in zip(*P))
    # Read the Latin square itself, invert it, and work with ordinary distances.
    S = [[row.index(h) for row in P] for h in R]
    rows = list(zip(*S))
    pairs = list(combinations(R, 2))
    Ds, grams, opt = [], [], []
    for h in R:
        L = [row[h:] + row[:h] for row in rows]
        H = [[row.index(j) for j in R] for row in L]
        F = [[2*v-n+1 for v in row] for row in H]
        assert H == [[(v-h) % n for v in row] for row in P]
        D = [sum(abs(x-y) for x, y in zip(H[i], H[j])) for i, j in pairs]
        G = [sum(x*y for x, y in zip(F[i], F[j])) for i, j in pairs]
        Ds.append(D)
        grams.append(G)
        assert all((g-f) == -2*n*(d-e)
                   for g, f, d, e in zip(G, grams[0], D, Ds[0]))
        I3 = sum(abs(3*d-n*(n+1)) for d in D)
        a = (n*(n+1)-2)//3
        assert 3*I3 >= 4*n*(n-1)
        assert (3*I3 == 4*n*(n-1)) == all(d in (a, a+2) for d in D)
        if 3*I3 == 4*n*(n-1):
            opt.append(h)
    stable = []
    for x in R:
        delta = [d-e for d, e in zip(Ds[(x+1) % n], Ds[x])]
        assert delta == [2*(n-(P[i][S[x][j]]-x) % n-(P[j][S[x][i]]-x) % n)
                         for i, j in pairs]
        if all(abs(v) <= 2 for v in delta):
            stable.append(x)
        if x in opt and (x+1) % n in opt:
            assert x in stable
    assert 2*len(opt) <= n+len(stable)
    for x, y in permutations(stable, 2):
        d = (y-x) % n
        if 2*d > n:
            continue
        T = [S[y].index(c) for c in S[x]]
        seen = set()
        for v in R:
            if v in seen:
                continue
            path = []
            while v not in seen:
                path.append(v)
                seen.add(v)
                v = T[v]
            assert v == path[0]
            length = len(path)
            assert length*(d+1) >= n+1
            def least(u):
                return min(u % n, -u % n)
            for i in range(length+1):
                for j in range(length+1):
                    f = P[path[i % length]][S[x][path[j % length]]]-x
                    assert least(f-d*(i-j)) <= abs(i-j)-(i > j)
            if opt:
                cap = (n-1)*sqrt(2*(n+4)/3)*sin(pi/n)
                for h in range(1, min(length, n//2+1)+1):
                    lower = sum(cos((2*i-h+1)*pi/n)**2 for i in range(h))
                    assert lower <= cap + 1e-8
    return tuple(opt), tuple(stable)


def all_four():
    V = range(4)
    perms = list(permutations(V))
    edges = {a: [b for b in perms if all(x != y for x, y in zip(a, b))]
             for a in perms}
    for a in perms:
        for b in edges[a]:
            for c in edges[a]:
                if c not in edges[b]:
                    continue
                yield [a, b, c, tuple(6-a[i]-b[i]-c[i] for i in V)]


def table(p):
    n = len(p)
    return [[p[(i+j) % n] for j in range(n)] for i in range(n)]


if __name__ == "__main__":
    assert rotations([[0]]) == ((0,), (0,))
    stats = Counter((len(a), len(s)) for a, s in map(rotations, all_four()))
    assert sum(stats.values()) == 576
    assert sum(a*v for (a, _), v in stats.items()) == 4*288
    print("Order 1 and all order-4 squares. (attaining, stable) counts", stats)
    assert rotations(table([0, 1, 2, 4, 3, 6, 5])) == ((4, 6), (0, 1, 2))
    for p in ([0, 1, 5, 3, 4, 2, 6], [0, 1, 6, 3, 4, 2, 5],
              [0, 1, 6, 4, 3, 11, 5, 8, 2, 10, 9, 7, 12]):
        a, s = rotations(table(p))
        print("Cyclic example", p, "attaining", a, "stable", s)
    for n in (7, 10, 13):
        assert rotations(table(range(n))) == ((), tuple(range(n)))
    # An order-10 Latin table with no assumption about a developed ordering.
    z = list(product(range(2), range(5)))
    P = [[5*(a ^ b)+(i+(-1)**a*j) % 5 for a, i in z] for b, j in z]
    print("Dihedral order 10", rotations(P))
    print("OK")
