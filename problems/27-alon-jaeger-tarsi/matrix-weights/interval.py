"""Interval proof of positive definite Fourier weights by rational elimination."""

from itertools import combinations
from json import loads
from math import isqrt
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def plus(a, b):
    return a[0] + b[0], a[1] + b[1]


def minus(a, b):
    return a[0] - b[1], a[1] - b[0]


def lin(t, a):
    x, y = t * a[0], t * a[1]
    return min(x, y), max(x, y)


def times(a, b, q):
    vals = [x * y for x in a for y in b]
    return min(vals) // q, -(-max(vals) // q)


def divide(a, b, q):
    require(b[0] * b[1] > 0, "pivot contains zero")
    return min(x * q // y for x in a for y in b), max(
        -(-x * q // y) for x in a for y in b
    )


def root(p, q, u):
    def exact(t):
        x, y = 2, t
        z = q + y
        for j in range(2, p // 2 + 1):
            x, y = y, t * y - q * q * x
            z = z * q + y
        return z

    require(0 < u < u + 1 < 2 * q and exact(u) < 0 < exact(u + 1), "root bracket")
    C = [(2 * q, 2 * q), (u, u + 1)]
    D = [(0, 0), (q, q)]
    for j in range(2, p):
        for T in [C, D]:
            T.append(minus(times(C[1], T[-1], q), T[-2]))
    return C, D


def det(A):
    if not A:
        return 1
    return sum(
        (-1) ** i * row[0] * det([r[1:] for j, r in enumerate(A) if i != j])
        for i, row in enumerate(A)
    )


def solve(A, J, free, q):
    nf = len(A[0])
    F = [i for i in range(nf) if i not in J]
    require(len(J) == len(A) and len(F) == len(free) == nf - len(A), "indices")
    require(J == sorted(set(J)) and min(J) >= 0 and max(J) < nf, "pivot list")
    B = []
    for row in A:
        z = (0, 0)
        for i, c in zip(F, free):
            z = minus(z, lin(c, row[i]))
        B.append([row[j] for j in J] + [z])
    for k in range(len(J)):
        i = max(range(k, len(B)), key=lambda t: abs(sum(B[t][k])))
        B[k], B[i] = B[i], B[k]
        pivot = B[k][k]
        for j in range(k + 1, len(J) + 1):
            B[k][j] = divide(B[k][j], pivot, q)
        for i, row in enumerate(B):
            if i == k:
                continue
            for j in range(k + 1, len(J) + 1):
                row[j] = minus(row[j], times(row[k], B[k][j], q))
    solution = [(0, 0)] * nf
    for i, x in zip(F, free):
        solution[i] = x * q, x * q
    for j, row in zip(J, B):
        solution[j] = row[-1]
    return solution


def verify(path):
    data = loads(Path(path).read_text())
    p, d = data["prime"], data["dimension"]
    a, q = data["left"], 10 ** data["precision"]
    X, B, J, F = (data[name] for name in ("letters", "bases", "pivots", "free"))
    require(
        all(
            type(t) is int
            for t in [p, d, a, q]
            + X
            + [u for S in B for v in S for u in v]
            + [u for L in J + F for u in L]
        ),
        "integer inputs",
    )
    require(p > 2 and all(p % i for i in range(2, isqrt(p) + 1)), "odd prime")
    require(
        len(X) == len(set(X)) == len(B) and min(X) >= 0 and max(X) < p,
        "distinct residues",
    )
    require(len(J) == len(F) == p // 2, "all sign pairs")
    require(all(len(v) == d for S in B for v in S) and d >= 2, "dimension")
    require(
        all(
            1 <= len(S) <= 2
            and det([[sum(x * y for x, y in zip(v, w)) for w in S] for v in S]) > 0
            for S in B
        ),
        "independent columns",
    )
    vectors = [v for S in B for v in S]
    require(any(det(list(G)) for G in combinations(vectors, d)), "spanning")
    require(len(vectors) ** 2 < p * d**2, "rank ratio")
    C, D = root(p, q, a)

    def coordinates(S, i, j):
        return [v[i] * v[j] for v in S] + [
            v[i] * w[j] + w[i] * v[j] for t, v in enumerate(S) for w in S[:t]
        ]

    margin = q
    for b, (piv, free) in enumerate(zip(J, F), 1):
        A = [
            [lin(c, T[b * x % p]) for x, S in zip(X, B) for c in coordinates(S, i, j)]
            for T in (C, D)
            for i in range(d)
            for j in range(i + 1)
        ]
        z = solve(A, piv, free, q)
        k = 0
        for S in B:
            diag = z[k]
            margin = min(margin, diag[0])
            if len(S) == 2:
                det2 = minus(times(diag, z[k + 1], q), times(z[k + 2], z[k + 2], q))
                margin = min(margin, det2[0])
            k += len(S) * (len(S) + 1) // 2
        require(k == len(z) and margin > 0, f"positive definiteness, frequency {b}")
    require(
        margin * 10**6 >= {19: 47000, 23: 51000, 29: 53000, 31: 1000000}[p] * q,
        "printed lower bound",
    )
    print(
        "p",
        p,
        "dimension",
        d,
        "cost",
        len(vectors),
        "systems",
        len(J),
        "least leading principal minor at least",
        margin * 1000000 // q,
        "millionths",
    )
    return margin, q


if __name__ == "__main__":
    for prime, dim, cost in [(19, 3, 13), (23, 3, 14), (29, 3, 16), (31, 2, 11)]:
        file = Path(__file__).with_name(f"p{prime}.json")
        meta = loads(file.read_text())
        if (meta["prime"], meta["dimension"], sum(map(len, meta["bases"]))) != (
            prime,
            dim,
            cost,
        ):
            raise ValueError("unexpected parameters")
        verify(file)
