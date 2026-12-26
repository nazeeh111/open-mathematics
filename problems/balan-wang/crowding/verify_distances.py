"""Check deletion records using the column Gramian and bordered minors.

Does not import the generator. No eigenvalue, convergence or optimality
claims are inferred from these finite probability and ratio intervals.
"""

import argparse
import json
from fractions import Fraction as Q
from itertools import combinations
from math import comb, gcd, isqrt
from pathlib import Path

from verify_profile import exact_div, grams, integer, require


def principal(rows):
    """Use scaled Schur complements in lexicographic order, including full bases."""
    _, _, gram, scale, r = grams(rows)
    m = len(rows[0])
    n = len(rows)
    table = {(): scale}

    def visit(key, remaining, mat, prev, norm):
        # mat is scale times the Schur complement times the leading determinant
        d = m - len(key)
        for a, j in enumerate(remaining):
            next_key = key + (j,)
            pivot = mat[a][a]
            require(pivot > 0, "not full spark")
            row_scale = norm * r[j]
            if d == 1:
                continue
            table[next_key] = exact_div(pivot, row_scale)
            if a + 1 == len(remaining):
                continue
            span = range(a + 1, len(remaining))
            child = [[0] * len(span) for _ in span]
            for i, u in enumerate(span):
                for v in range(u, len(remaining)):
                    w = exact_div(mat[u][v] * pivot - mat[u][a] * mat[a][v], prev)
                    child[i][v - a - 1] = w
                    child[v - a - 1][i] = w
            visit(next_key, remaining[a + 1 :], child, pivot, row_scale)

    visit((), tuple(range(n)), gram, scale, 1)
    return table


def verify(obj):
    require(obj.get("format") == "bw-deletion-v1", "format")
    rows = obj["rows"]
    require(type(rows) is list and len(rows) >= 5 and len(rows) % 2, "row count")
    n = len(rows)
    m = (n + 1) // 2
    require(
        all(
            type(x) is list and len(x) == m and all(integer(t) for t in x) and any(x)
            for x in rows
        ),
        "rows",
    )
    t = obj["threshold"]
    require(
        type(t) is list
        and len(t) == 2
        and all(integer(x) and x > 0 for x in t)
        and gcd(*t) == 1,
        "threshold",
    )
    d = obj["den"]
    require(integer(d) and d > 0, "denominator")
    values = obj["levels"]
    ratios = obj["ratios"]
    require(set(values) == {str(h) for h in range(1, m)}, "levels")
    require(set(ratios) == {str(h) for h in range(1, m - 1)}, "ratios")
    p = principal(rows)
    s = 10**11 * (m + 1) * d
    masses = {}
    counts = 0
    tests = 0

    def enclose(pair, low, high):
        require(
            type(pair) is list and len(pair) == 2 and all(integer(x) for x in pair),
            "interval",
        )
        a, b = pair
        require(0 <= a <= b <= a + 2 and a <= low * d <= high * d <= b, "enclosure")

    for size in range(m):
        h = m - size
        total = comb(n, size)
        groups = [0] * (size + 1)
        weight = [0] * (size + 1)
        restores = 0
        weighted = 0
        for subset in combinations(range(n), size):
            counts += 1
            # Attest each floor via integer inequalities.
            a = p[subset]
            w = isqrt((p[()] * s * s) // a)
            require(w * w * a <= p[()] * s * s < (w + 1) ** 2 * a, "reciprocal volume")
            omit = [subset[:i] + subset[i + 1 :] for i in range(size)]
            above = sum(m * t[1] ** 2 * a >= t[0] ** 2 * p[j] for j in omit)
            groups[above] += 1
            weight[above] += w
            for i, j in combinations(range(size), 2):
                twice = subset[:i] + subset[i + 1 : j] + subset[j + 1 :]
                left = p[omit[i]]
                right = p[omit[j]]
                require(a * p[twice] <= left * right, "deletion monotonicity")
                # left = p(K-i). If i is restored, j was the deleted label.
                for first, second in [(left, right), (right, left)]:
                    tests += 1
                    if (
                        4 * m * a * t[1] ** 2 <= first * t[0] ** 2
                        and m * second * t[1] ** 2 >= p[twice] * t[0] ** 2
                    ):
                        restores += 1
                        weighted += w
        mass = sum(weight)
        masses[h] = (Q(mass, total), Q(mass + total, total))
        if not size:
            continue
        record = values[str(h)]
        require(integer(record["sets"]) and record["sets"] == total, "sets")
        c = record["count_histogram"]
        require(
            type(c) is list and all(integer(a) for a in c) and c == groups, "counts"
        )
        hist = record["mass_histogram"]
        require(type(hist) is list and len(hist) == len(groups), "bins")
        for bucket, a, b in zip(hist, weight, groups, strict=True):
            enclose(bucket, Q(a, mass + total), Q(a + b, mass))
        if size > 1:
            hits = record["restored_triples"]
            require(integer(hits) and hits == restores, "restoration count")
            pairs = size * (size - 1)
            enclose(
                record["restored_probability"],
                Q(weighted, pairs * (mass + total)),
                Q(weighted + restores, pairs * mass),
            )
        else:
            require(
                "restored_triples" not in record
                and "restored_probability" not in record,
                "no pair at size one",
            )
    for h in range(1, m - 1):
        base = masses[h]
        other = masses[h + 2]
        enclose(
            ratios[str(h)], m * other[0] / (h * base[1]), m * other[1] / (h * base[0])
        )
    return f"m={m} verified {comb(n, m)} bases, {counts - 1} nonempty short sets and {tests} ordered deletion tests"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", type=Path, nargs="+")
    for path in parser.parse_args().files:
        print(path, verify(json.loads(path.read_text())), flush=True)
