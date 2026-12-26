"""Independent checker for the Parseval score and projected-direction statistics.

Construct the column Gramian over the rationals, and the row Gramian
using its inverse. No imports from the generator or optimization code.
"""

import argparse
import json
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
from math import comb, isqrt, lcm, prod
from pathlib import Path


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def integer(k):
    return type(k) is int


def grams(x):
    m = len(x[0])
    r = [sum(u * u for u in row) for row in x]
    d = lcm(*r)
    g = [
        [[u * v * (d // q) for u in row] for v in row]
        for row, q in zip(x, r, strict=True)
    ]
    h = [[sum(a[i][j] for a in g) for j in range(m)] for i in range(m)]
    # Solve H * C = X^T with H = d * Gram. H must be positive definite.
    c = [list(map(Q, row)) + [Q(v[i] * d) for v in x] for i, row in enumerate(h)]
    for i in range(m):
        y = c[i][i]
        require(y > 0, "singular column Gram")
        c[i] = [z / y for z in c[i]]
        for k in range(m):
            if k != i:
                c[k] = [z - c[k][i] * t for z, t in zip(c[k], c[i], strict=True)]
    # det(Gram) times the product of squared row lengths clears every
    # minor of X * Gram^-1 * X^T, by complementary minors and Cauchy-Binet.
    t, rem = divmod(eliminate(h, m)[0] * prod(r), d**m)
    require(t > 0 and rem == 0, "determinant denominator")
    require(
        all(t % v.denominator == 0 for row in c for v in row[m:]), "inverse denominator"
    )
    cols = list(zip(*[[int(t * v) for v in row[m:]] for row in c], strict=True))
    a = [[sum(u * v for u, v in zip(b, w, strict=True)) for w in cols] for b in x]
    require(
        all(a[i][j] == a[j][i] for i, j in combinations(range(len(x)), 2)), "symmetry"
    )
    return g, h, a, t, r


def exact_div(a, b):
    q, r = divmod(a, b)
    require(r == 0, "nonintegral minor")
    return q


def eliminate(a, count, scale=1):
    """Leading Bareiss pivots, yielding a determinant and scaled Schur complement."""
    # The input is scale times a rational matrix. Each new entry is
    # scale times a bordered minor, also for the empty leading block.
    prev = scale
    for _ in range(count):
        pivot = a[0][0]
        if pivot <= 0:
            return None, None
        a = [
            [
                exact_div(v * pivot - row[0] * w, prev)
                for v, w in zip(row[1:], a[0][1:], strict=True)
            ]
            for row in a[1:]
        ]
        prev = pivot
    return prev, a


def check_score(rec, g, h):
    n, m = len(g), len(h)
    a, b, d = (rec[name] for name in ("lo", "hi", "den"))
    require(
        all(integer(v) for v in (a, b, d)) and b == a + 1 and 0 < a and d >= b,
        "score interval",
    )
    w = rec["witness"]
    require(
        type(w) is list
        and len(w) == m
        and all(integer(v) and 0 <= v < n for v in w)
        and w == sorted(set(w)),
        "witness indices",
    )
    require(integer(rec["blocks"]) and rec["blocks"] == comb(n, m), "block count")

    def trial(indices, z, screen):
        matrix = [
            [
                d * d * sum(g[k][i][j] for k in indices) - z * z * h[i][j]
                for j in range(m)
            ]
            for i in range(m)
        ]
        if screen:
            # Truncate entries to accelerate the sign test. Subtracting
            # m from each diagonal dominates the norm of the rounding error.
            s = max(0, max(abs(v).bit_length() for row in matrix for v in row) - 104)
            small = [
                [(v >> s) - (m if i == j else 0) for j, v in enumerate(row)]
                for i, row in enumerate(matrix)
            ]
            if eliminate(small, m)[0] is not None:
                return True
        return eliminate(matrix, m)[0] is not None

    require(not trial(w, b, False), "upper endpoint")
    for indices in combinations(range(n), m):
        require(trial(indices, a, True), "lower endpoint")


def packing(near):
    size = len(near)
    for k in range(size, 0, -1):
        for sites in combinations(range(size), k):
            if not any((i, j) in near[i] for i, j in combinations(sites, 2)):
                return k
    raise ArithmeticError("empty projection")


def check_directions(rec, gram, t, r):
    n = len(r)
    m = (n + 1) // 2
    size = m + 2
    den = rec["den"]
    require(integer(den) and den > 0, "angular scale")
    scale = den * (den + size) * 10**12
    number = Counter()
    weight = Counter()
    total_lo = total_hi = pairs = 0
    for G in combinations(range(n), m - 3):
        order = G + tuple(j for j in range(n) if j not in G)
        det, res = eliminate([[gram[i][j] for j in order] for i in order], len(G), t)
        require(det is not None, "deficient projection")
        w = isqrt((scale**2 * t * prod(r[i] for i in G)) // det)
        near = [set() for _ in range(size)]
        energy = 0
        for i, j in combinations(range(size), 2):
            q = res[i][i] * res[j][j]
            cross = res[i][j] ** 2
            require(q > cross, "coincident directions")
            # The projected cosine squared exceeds 1 - 1/m.
            if m * cross > (m - 1) * q:
                near[i].add((i, j))
            energy += isqrt((scale**2 * q) // (q - cross))
            pairs += 1
        k = packing(near)
        number[k] += 1
        weight[k] += w
        total_lo += 2 * w * energy
        total_hi += 2 * (w + 1) * (energy + comb(size, 2))

    count = comb(n, m - 3)
    require(
        integer(rec["projections"])
        and count == rec["projections"] == sum(number.values()),
        "projection count",
    )
    require(
        integer(rec["unordered_pairs"])
        and rec["unordered_pairs"] == pairs == count * comb(size, 2),
        "pair count",
    )
    mass = sum(weight.values())

    def inside(bounds, lo, hi, factor=1):
        require(
            type(bounds) is list
            and len(bounds) == 2
            and all(integer(i) for i in bounds)
            and 0 <= bounds[0] <= bounds[1]
            and bounds[1] - bounds[0] <= 2,
            "interval",
        )
        require(
            bounds[0] * (mass + count) * factor <= den * lo
            and bounds[1] * mass * factor >= den * hi,
            "enclosure",
        )

    table = rec["by_packing_size"]
    require(sorted(map(str, number)) == sorted(table), "packing sizes")
    for k in number:
        row = table[str(k)]
        require(integer(row["count"]) and row["count"] == number[k], "packing count")
        inside(row["probability"], weight[k], weight[k] + number[k])
    s = sum(k * w for k, w in weight.items())
    inside(rec["mean_packing_size"], s, s + sum(k * c for k, c in number.items()))
    inside(rec["mean_energy"], total_lo, total_hi, scale * m * m)


def verify(rec):
    require(rec.get("format") == "bw-parseval-profile-v1", "record format")
    x = rec["rows"]
    require(type(x) is list and len(x) >= 5 and len(x) % 2, "row count")
    m = (len(x) + 1) // 2
    require(
        all(
            type(row) is list
            and len(row) == m
            and all(integer(z) for z in row)
            and any(row)
            for row in x
        ),
        "directions",
    )
    g, h, gram, t, r = grams(x)
    check_score(rec["omega"], g, h)
    a = rec["angular"]
    require(a["den"] == rec["omega"]["den"], "common scale")
    check_directions(a, gram, t, r)
    return f"m={m} verified {comb(len(x), m)} blocks and {a['projections']} projections, {a['unordered_pairs']} unordered pairs"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    for path in parser.parse_args().files:
        print(path, verify(json.loads(path.read_text())), flush=True)
