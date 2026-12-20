"""Independent Fourier certificate via the integral cyclic group ring.

The verification of the weights (after 'make') does not depend on
multilinear determinant identities. We test the convolution equations
coefficient by coefficient and enclose scalar evaluations separately.
"""

import json
from functools import cache
from itertools import combinations
from math import comb, gcd, isqrt
from pathlib import Path


def expect(value, where):
    if not value:
        raise ArithmeticError(where)


def determinant(rows):
    # Bareiss elimination over Z.
    if not rows:
        return 1
    a = list(map(list, rows))
    n = len(a)
    sign, prev = 1, 1
    for i in range(n - 1):
        j = next((j for j in range(i, n) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            sign = -sign
        x = a[i][i]
        for j in range(i + 1, n):
            for k in range(i + 1, n):
                a[j][k] = (x * a[j][k] - a[i][k] * a[j][i]) // prev
        prev = x
    return sign * a[-1][-1]


def product_cols(groups):
    res = []
    for r, B in enumerate(groups):
        d = len(B[0])
        V = [(v, v) for v in B] + [(v, w) for v, w in combinations(B, 2)]
        for k, (v, w) in enumerate(V):
            M = [
                v[i] * w[j] + (k >= len(B)) * v[j] * w[i]
                for i in range(d)
                for j in range(i, d)
            ]
            res.append((r, M))
    return res


def make(p, b, labels, columns, T, free):
    k = len(T) // 2
    fixed = {
        i: x for i, x in zip((a for a in range(len(columns)) if a not in T), free) if x
    }

    @cache
    def vals(S):
        return sum(labels[i] for i in S), determinant([columns[i] for i in S])

    def minor(J):
        f = [0] * p
        for S in combinations(range(2 * k), k):
            a, v = vals(tuple(J[j] for j in S))
            c, w = vals(tuple(J[j] for j in range(2 * k) if j not in S))
            f[b * (a - c) % p] += (-1) ** (sum(S) - k * (k - 1) // 2) * v * w
        return f

    D = minor(T)
    rows = [[z * q for q in D] for z in free]
    W = []
    for i in range(len(columns)):
        if i not in T:
            W.append(rows.pop(0))
            continue
        j = T.index(i)
        summands = [(m, minor(T[:j] + [a] + T[j + 1 :])) for a, m in fixed.items()]
        W.append([-sum(m * g[t] for m, g in summands) for t in range(p)])
    if k % 2:
        # Divide an odd weight by Z-Z^(-1), in the nontrivial component.
        R = []
        for v in W:
            y = [0] * p
            for j in range(1, p // 2 + 1):
                for e in range(1 - j, j, 2):
                    y[e % p] += v[j]
            R.append([p * r - sum(y) for r in y])
        W = R
    q = gcd(*(x for v in W for x in v))
    expect(q > 0, "nonzero minors")
    return [[x // q for x in v] for v in W]


def evaluate(p, a, q):
    # Chebyshev expansions from binomial coefficients.
    h = p // 2

    def D(j):
        return [
            (-1) ** ((j - 1 - i) // 2) * comb((j - 1 + i) // 2, i)
            if j > i and (j - i) % 2
            else 0
            for i in range(h + 1)
        ]

    C = [[x - y for x, y in zip(D(j + 1), D(j - 1))] for j in range(h + 1)]

    def expansion(poly):
        return [sum(v * r[i] for r, v in zip(C, poly)) for i in range(h + 1)]

    def at(f, t):
        return sum(c * t**j * q ** (h - j) for j, c in enumerate(f))

    F = expansion([1] * (h + 1))
    expect(0 < a < a + 1 < 2 * q and at(F, a) < 0 < at(F, a + 1), "root endpoints")

    def enclose(row):
        expect(all(row[-k] == row[k] for k in range(1, h + 1)), "real")
        f = expansion(row[: h + 1])
        lower = at(f, a)
        error = q ** (h - 1) * sum(
            abs(c) * j * 2 ** max(j - 1, 0) for j, c in enumerate(f)
        )
        return lower, error

    return enclose


def verify(path):
    data = json.loads(Path(path).read_text())
    p, d = data["prime"], data["dimension"]
    a, q = data["left"], 10 ** data["precision"]
    E, B, T, F = (data[x] for x in ["letters", "bases", "pivots", "free"])
    expect(
        type(p) is int and p > 2 and all(p % i for i in range(2, 1 + isqrt(p))), "prime"
    )
    expect(len(E) == len(B) == len(set(E)) and min(E) >= 0 and max(E) < p, "labels")
    expect(
        all(
            type(x) is int
            for x in [a, q, d]
            + E
            + [x for v in B for u in v for x in u]
            + [x for u in T + F for x in u]
        ),
        "inputs",
    )
    expect(all(0 < len(m) <= 2 for m in B), "block sizes")
    vectors = [u for m in B for u in m]
    expect(all(len(v) == d for v in vectors) and len(vectors) ** 2 < d * d * p, "cost")
    expect(any(determinant(Y) for Y in combinations(vectors, d)), "span")
    expect(len(T) == len(F) == p // 2, "frequencies")
    groups = product_cols(B)
    X, M = zip(*[(E[i], v) for i, v in groups])
    enclose = evaluate(p, a, q)
    signs = []
    sol = []
    for b, (piv, free) in enumerate(zip(T, F), 1):
        expect(len(piv) == d * (d + 1) and len(free) + len(piv) == len(M), "pivot size")
        W = make(p, b, X, M, piv, free)
        # Verify both operator identities as formal Laurent coefficients.
        for t in range(p):
            for L in zip(*M):
                expect(
                    sum(v * y[(t - b * x) % p] for v, y, x in zip(L, W, X)) == 0,
                    "group ring",
                )
        z = list(map(enclose, W))
        sign = 1 if z[0][0] > 0 else -1
        signs.append(sign)
        sol.append([[c * sign for c in v] for v in W])
        off = 0
        for block in B:
            x, r = z[off]
            lo = x * sign - r
            expect(lo > 0, "first diagonal")
            if len(block) == 2:
                y, s = z[off + 1]
                u, t = z[off + 2]
                expect(lo * (sign * y - s) > (abs(u) + t) ** 2, "positive determinant")
            off += len(block) * (len(block) + 1) // 2
        print("exact", p, b, "sign", sign, flush=True)
    print(
        "Events",
        p,
        len(sol) * p * len(M[0]),
        "scalar identities and",
        len(sol) * len(B),
        "positive definite blocks",
        flush=True,
    )


if __name__ == "__main__":
    for prime, dim, cost in [(19, 3, 13), (23, 3, 14), (29, 3, 16), (31, 2, 11)]:
        file = Path(__file__).with_name(f"p{prime}.json")
        meta = json.loads(file.read_text())
        if (meta["prime"], meta["dimension"], sum(map(len, meta["bases"]))) != (
            prime,
            dim,
            cost,
        ):
            raise ValueError("unexpected parameters")
        verify(file)
