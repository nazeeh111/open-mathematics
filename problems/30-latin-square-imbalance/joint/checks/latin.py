"""Small exact constructions with explicitly verified integral flows.

Run from this repository or the ancillary directory. No use of a
large-order estimate as a finite test.
"""
from random import Random
from operator import sub
from math import lcm
from bisect import bisect_left, bisect_right
from itertools import product
from flow import Flow, slabs, validate, perfect, folded

points = list(product(range(3), repeat=2))
directions = [(1, 0), (0, 1), (1, 1), (1, 2)]


def det(x, y):
    return (x[0]*y[1]-x[1]*y[0]) % 3


def prime(p):
    return p > 1 and all(p % d for d in range(2, p))


def construct(s, B, primes, K, seed):
    rng = Random(seed)
    assert len(primes) == s-1 and s > 3 and prime(s)
    assert all(prime(p) and p > s for p in primes)
    n = B + 4*sum(primes)
    R = (n+s-1)//s
    A = min(R//8, (min(primes)-1)//2)
    assert R <= B and 0 <= R-8*A <= A
    classes = [(a, x) for a in range(A) for x in points
               if x != (0, 0) or a < R-8*A]
    rows = [(a, x, u) for a, x in classes for u in range(s)][:n]
    partial = [i for i, t in enumerate(rows) if t[:2] == classes[-1]]
    assert partial == list(range(n-len(partial), n))
    U = lcm(2*n, 2*B, *(3*s*p for p in primes))
    # The first block uses the same order to resolve ties in every column.
    a0 = perfect(2*B+1)
    tie = rng.sample(range(n), n)
    Z = [[] for _ in rows]
    Y = [[] for _ in rows]

    def add(y, t):
        order = sorted(range(n), key=lambda i: (y[i], t[i]))
        z = [None]*n
        for k, i in enumerate(order):
            z[i] = (2*k+1)*(U//(2*n))
        for i in range(n):
            Z[i].append(z[i])
            Y[i].append(y[i])

    for b in range(B):
        add([(2*a0[i//s][b]+1)*(U//(2*B)) for i in range(n)], tie)
    v0 = list(range(1, s))
    sigma = rng.sample(v0, s-1)
    offset = [rng.randrange(s) for _ in range(A)]
    chunks = max(1, (s-1)//K)
    for v, p in zip(v0, primes):
        if (v-1) % chunks == 0 or (v > 1 and primes[v-2] != p):
            z = [[rng.randrange(s) for _ in directions] for _ in range(A)]
        for j, e in enumerate(directions):
            z[A-1][j] = rng.randrange(s)
            slope = [t*rng.choice([-1, 1]) for t in rng.sample(range(1, (p+1)//2), A)]
            phase = [(det(x, e)*s + 3*((v if a < A-1 else sigma[v-1])*u+
                      z[a][j]+offset[a]))*(U//(3*s)) % U for a, x, u in rows]
            add([2*folded(U, t) for t in phase],
                [(i//s, int(2*t > U)) for i, t in enumerate(phase)])
            for b in range(1, p):
                y = [2*folded(U, slope[a]*b*(U//p)+phase[i])
                     for i, (a, x, u) in enumerate(rows)]
                vals = sorted(y[i] for i in partial)
                for i, value in enumerate(y):
                    Y[i].append(value)
                    # All regular columns use the same denominator n*U after warping.
                    Z[i].append((n-len(vals))*value+U*bisect_left(vals, value))
    for i in range(n):
        assert len(Y[i]) == n
        for t in range(B):
            Z[i][t] *= n
        k = B
        for p in primes:
            for _ in directions:
                Z[i][k] *= n
                k += p
        assert k == n
        # First-block slots take priority in bins of size at least 4.
        bins = slabs(n, 4)
        taken = set()
        for j in sorted(range(B), key=Z[i].__getitem__):
            orig = Z[i][j]//U
            index = bisect_right(bins, orig)-1
            low, high = bins[index:index+2]
            rank = min((x for x in range(low, high) if x not in taken),
                       key=lambda x: abs(x-orig))
            taken.add(rank)
            Z[i][j] = rank
        order = sorted(range(B, n), key=Z[i].__getitem__)
        for rank, j in zip(sorted(set(range(n))-taken), order):
            Z[i][j] = rank
    return Z, Y, U, len(partial), rng


def colour(n, edges, ranks, rng):
    """Euler splitting for even degrees, integral matching for odd degrees."""
    d = len(ranks)
    if d == 1:
        assert len(edges) == n
        for i, j in edges:
            yield i, j, ranks[0]
        return
    if d % 2:
        a, b = 2*n, 2*n+1
        F = Flow(b+1)
        for i in range(n):
            F.edge(a, i, 1)
            F.edge(n+i, b, 1)
        rng.shuffle(edges)
        arcs = [(i, j, F.edge(i, n+j, 1)) for i, j in edges]
        assert F.send(a, b) == n
        rest = []
        for i, j, ar in arcs:
            if ar[1]:
                rest.append((i, j))
            else:
                yield i, j, ranks[-1]
        yield from colour(n, rest, ranks[:-1], rng)
    else:
        adj = [set() for _ in range(2*n)]
        for i, j in edges:
            adj[i].add(n+j)
            adj[n+j].add(i)
        halves = [[], []]
        for v in range(n):
            while adj[v]:
                i = v
                while adj[i]:
                    j = adj[i].pop()
                    adj[j].remove(i)
                    halves[int(i >= n)].append((min(i, j), max(i, j)-n))
                    i = j
                assert i == v
        for part, rank in zip(halves, (ranks[:d//2], ranks[d//2:])):
            yield from colour(n, part, rank, rng)


def route(Z, w, rng):
    n = len(Z)
    assert all(sorted(row) == list(range(n)) for row in Z)
    boundaries = slabs(n, 4*w)
    part = [[bisect_right(boundaries, t)-1 for t in row] for row in Z]
    moved = set()
    total = 0
    for k in boundaries[1:-1]:
        start, end = 2*n, 2*n+1
        F = Flow(end+1)
        supply = 0
        for j, col in enumerate(zip(*Z)):
            d = sum(t < k for t in col)-k
            if d > 0:
                supply += d
                F.edge(start, j, d)
            if d < 0:
                F.edge(j, end, -d)
        arcs = []
        for i, row in enumerate(Z):
            for j, t in enumerate(row):
                if k-w <= t < k:
                    arcs.append((i, j, 1, F.edge(j, n+i, 1)))
                if k <= t < k+w:
                    arcs.append((i, j, -1, F.edge(n+i, j, 1)))
        f = F.send(start, end)
        if f != supply:
            return None
        total += supply
        for i, j, sign, arc in arcs:
            if arc[1] == 0:
                assert (i, j) not in moved
                moved.add((i, j))
                part[i][j] += sign
    P = [[-1]*n for _ in Z]
    for h, (lo, hi) in enumerate(zip(boundaries, boundaries[1:])):
        cells = [(i, j) for i in range(n) for j in range(n) if part[i][j] == h]
        assert len(cells) == n*(hi-lo)
        for i, j, t in colour(n, cells, list(range(lo, hi)), rng):
            P[i][j] = t
    validate(P)
    assert max(abs(x-z) for r, t in zip(P, Z) for x, z in zip(r, t)) <= 10*w
    return P, total, len(moved)


def test(params):
    Z, Y, U, r, rng = construct(*params)
    n = len(Y)
    # Independent check of the real array moment on each row.
    assert all(abs(6*sum(y*(U-y) for y in row)-n*U**2) <=
               (4*len(params[2])+min(params[2]))*U**2//min(params[2]) for row in Y)
    for w in range(3, n//8+1):
        solution = route(Z, w, rng)
        if solution:
            break
    assert solution
    P, flow, moves = solution
    # Recover the ordinary square L, verify it, and recompute the positions.
    L = [[-1]*n for _ in P]
    for i, row in enumerate(P):
        for j, k in enumerate(row):
            L[i][k] = j
    validate(L)
    assert P == [[row.index(j) for j in range(n)] for row in L]
    d = [sum(map(abs, map(sub, row, t))) for i, row in enumerate(P) for t in P[:i]]
    assert len(d) == n*(n-1)//2 and all(x % 2 == 0 for x in d)
    assert 6*sum(d) == n*n*(n*n-1)
    print('order', n, 'last size', r, 'w', w, 'demand', flow, 'moves', moves,
          'range', min(d), max(d), '3I', sum(abs(3*x-n*(n+1)) for x in d), flush=True)


if __name__ == '__main__':
    test((5, 44, [11]*4, 1, 240))
    test((5, 54, [13]*4, 4, 500))
    test((7, 74, [17]*5+[19], 2, 212))
