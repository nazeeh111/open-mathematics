"""Independent exact verification for prefix-score and lift examples.

The score verifier builds the orthogonal projector onto each prefix by
solving rational normal equations. It works in the selected row space,
with integer division only to remove common factors. It imports no other
file from the study. The optional table comparison uses expansion by
minors and tests all individual adjacent ratios on the returned spans.
"""

import argparse
import json
from decimal import Decimal
from fractions import Fraction as F
from itertools import combinations
from math import gcd, lcm
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def projector(data, r):
    n = len(data)
    x = [row[:r] for row in data]
    a = []
    for col in zip(*x, strict=True):
        row = [
            sum(s * t for s, t in zip(col, v, strict=True))
            for v in zip(*x, strict=True)
        ]
        a.append([F(z) for z in row + list(col)])
    for i in range(r):
        check(a[i][i] > 0, "singular basis")
        v = a[i][i]
        a[i] = [s / v for s in a[i]]
        for j in range(r):
            if i != j:
                v = a[j][i]
                if v:
                    a[j] = [s - v * t for s, t in zip(a[j], a[i], strict=True)]
    p = [[sum(row[k] * a[k][r + j] for k in range(r)) for j in range(n)] for row in x]
    d = lcm(*(q.denominator for row in p for q in row))
    b = [[int(q * d) for q in row] for row in p]
    check(sum(row[i] for i, row in enumerate(b)) == d * r, "trace")
    check(
        all(
            b[i][j] == b[j][i]
            and sum(b[i][k] * b[k][j] for k in range(n)) == d * b[i][j]
            for i in range(n)
            for j in range(i, n)
        ),
        "projection",
    )
    return b, d


def nonsingular_positive(b, d, S, num, den):
    # Eliminate the last coordinate instead of the first. A single
    # positive rescaling of the remaining symmetric matrix is harmless.
    a = [[b[i][j] * den**2 - (d * num**2 if i == j else 0) for j in S] for i in S]
    while a:
        z = a[-1][-1]
        if z <= 0:
            return False
        a = [
            [s * z - row[-1] * t for s, t in zip(row[:-1], a[-1][:-1], strict=True)]
            for row in a[:-1]
        ]
        if len(a) > 1:
            g = gcd(*(s for row in a for s in row))
            if g > 1:
                a = [[s // g for s in row] for row in a]
    return True


def parse(z):
    check(
        type(z) is dict
        and z.get("version") == "prefix-score-1"
        and set(z) == {"version", "rank", "lo", "hi", "den", "rows", "witness"},
        "bad header",
    )
    a = z["rows"]
    check(type(a) is list and len(a) >= 2, "shape")
    n = len(a)
    flag = z["rank"] == "flag"
    rank = n if flag else z["rank"]
    check(type(rank) is int and 1 <= rank <= n, "dimension")
    check(
        all(
            type(row) is list and len(row) == rank and all(type(v) is int for v in row)
            for row in a
        ),
        "integer matrix",
    )
    check(
        all(type(z[k]) is int for k in ["lo", "hi", "den"])
        and 0 < z["lo"] < z["hi"] <= z["den"]
        and z["hi"] == z["lo"] + 1,
        "bracket",
    )
    check(
        type(z["witness"]) is list and all(type(k) is int for k in z["witness"]),
        "row witness",
    )
    return a, n, range(1, n + 1) if flag else [rank]


def audit(z):
    a, n, ranks = parse(z)
    passed = 0
    upper = False
    for r in ranks:
        b, d = projector(a, r)
        for S in combinations(range(n), r):
            check(nonsingular_positive(b, d, S, z["lo"], z["den"]), f"lower {S}")
            passed += 1
            if S == tuple(z["witness"]):
                check(not nonsingular_positive(b, d, S, z["hi"], z["den"]), "upper")
                upper = True
    check(upper, "missing upper witness")
    return passed


def all_minors(a):
    # Expand the last column in every prefix, sharing the smaller minors.
    last = {(): 1}
    for r in range(1, len(a[0]) + 1):
        values = {}
        for S in combinations(range(len(a)), r):
            values[S] = sum(
                (1 if (r - 1 - j) % 2 == 0 else -1)
                * a[i][r - 1]
                * last[S[:j] + S[j + 1 :]]
                for j, i in enumerate(S)
            )
        yield values
        last = values


def relations(p, n, r):
    """Enumerate by unions. Opposite subsets give each product once."""
    labels = frozenset(range(n))
    flag = r == "flag"
    for j in range(3, n + 1) if flag else [r + 2]:
        for u in combinations(labels, j):
            U = frozenset(u)
            for x in combinations(u, 3 if flag else 4):
                E = frozenset(x)
                S = U - E
                # In the single-layer case each unordered partition
                # has a unique part of size two containing x[0].
                subsets = (
                    [frozenset([i]) for i in x]
                    if flag
                    else [frozenset([x[0], i]) for i in x[1:]]
                )
                products = [p[S | L] * p[U - L] for L in subsets]
                a, b, c = sorted(products)
                yield F(abs(a + b - c), c)


def inspect(record, n, r):
    check(
        type(record) is dict
        and set(record) == {"version", "rank", "n", "layers"}
        and record["version"] == "absolute-1"
        and type(record["n"]) is int
        and record["n"] == n
        and type(record["rank"]) is type(r)
        and record["rank"] == r,
        "incompatible table",
    )
    flag = r == "flag"
    check(n >= 5 if flag else 2 <= r <= n - 2, "table size")
    sizes = range(n + 1) if flag else [r]
    layers = record["layers"]
    check(
        type(layers) is dict and set(layers) == {str(i) for i in sizes},
        "missing or extra layer",
    )
    p = {}
    for j in sizes:
        values = layers[str(j)]
        check(
            type(values) is list and all(type(x) is int and x > 0 for x in values),
            "layer entries",
        )
        for S, x in zip(combinations(range(n), j), values, strict=True):
            p[frozenset(S)] = x
    return p


def compare(z, record):
    """Validate the score as well as the supplied table before comparing."""
    audit(z)
    return compare_checked(z, record)


def compare_checked(z, record):
    """Compare the table after a successful audit(z) of this exact record."""
    a, n, ranks = parse(z)
    r = z["rank"]
    p = inspect(record, n, r)
    width = F(1)
    discrepancy = F(0)
    # Delete each possible element from a set and adjoin an outside label.
    universe = frozenset(range(n))
    for j, actual in enumerate(all_minors(a), 1):
        if j not in ranks:
            continue
        for S, value in actual.items():
            check(value != 0, "vanishing minor")
            I = frozenset(S)
            for i in I:
                for k in universe - I:
                    J = (I - {i}) | {k}
                    other = actual[tuple(sorted(J))]
                    check(other != 0, "vanishing minor")
                    ratio = F(p[I], p[J])
                    width = max(width, ratio)
                    discrepancy = max(discrepancy, abs(ratio - abs(F(value, other))))
    error = max(relations(p, n, r))
    G = 2 * n * width
    if r == "flag":
        check(10000 * n**3 * width**6 * error <= 1, "triple error")
        h = 6 * n * n * width * (30 * width**4 * error)
    else:
        v = r if n == 2 * r - 1 else n
        check(100 * v**3 * width**2 * error <= 1, "four-label error")
        h = 3 * n * n * width * error
    check(G * h < 1 and discrepancy <= G * h / (1 / G - h), "recovered adjacent ratios")
    check(
        F(z["lo"], z["den"]) >= 1 / (3 * n * width),
        "floor exceeds certified lower endpoint",
    )
    return width, discrepancy


def load_exact(path):
    return json.loads(path.read_bytes(), parse_int=lambda s: int(Decimal(s)))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("scores", type=Path, nargs="+")
    p.add_argument("--table", type=Path, help="compare one score record to a table")
    o = p.parse_args()
    if o.table and len(o.scores) != 1:
        p.error("--table requires one record")
    for path in o.scores:
        z = load_exact(path)
        print(path.name, audit(z), "row blocks verified", flush=True)
        if o.table:
            k, e = compare_checked(z, load_exact(o.table))
            print(
                "width",
                f"{Decimal(k.numerator):f}/{Decimal(k.denominator):f}",
                "max absolute adjacent ratio error at most",
                format(
                    Decimal(
                        (e.numerator * 10**16 + e.denominator - 1) // e.denominator
                    ),
                    "f",
                ),
                "/ 10^16",
            )
