"""Exact certificates for optimal Parseval conditioning in a projective class."""

import argparse
import json
from itertools import combinations
from math import comb
from pathlib import Path

from verify import need, positive, read, vector, weighted_sum


def data(rows):
    need(type(rows) is list and len(rows) >= 3 and type(rows[0]) is list, "array")
    n, m = len(rows), len(rows[0])
    need(2 <= m < n and all(vector(x, m) for x in rows), "array shape and entries")
    prev = {0: 1}
    for k in range(1, m + 1):
        current = {}
        for I in combinations(range(n), k):
            mask = sum(1 << i for i in I)
            z = 0
            for i in I:
                z = z * -1 + rows[i][k - 1] * prev[mask ^ (1 << i)]
            current[mask] = z
        prev = current
    need(all(prev.values()), "full spark")
    return n, m, prev


def all_charts(n, m, minor):
    for mask, det in minor.items():
        B = [i for i in range(n) if mask >> i & 1]
        C = [j for j in range(n) if not mask >> j & 1]
        nums = [[abs(minor[mask ^ (1 << i) ^ (1 << j)]) for i in B] for j in C]
        yield B, C, abs(det), nums


def weights(r, n):
    return type(r) is list and len(r) == n and all(type(u) is int and u > 0 for u in r)


def squared_lower(rows, w, lo, d):
    """Use only the column Gram inequalities. No sign test or optimizer call."""
    m = len(rows[0])
    total = weighted_sum(rows, w)
    count = 0
    for B in combinations(range(len(w)), m):
        part = weighted_sum([rows[i] for i in B], [w[i] for i in B])
        mat = [
            [d * d * part[i][j] - lo * lo * total[i][j] for j in range(m)]
            for i in range(m)
        ]
        need(positive(mat), f"signed test {B}")
        count += 1
    need(count == comb(len(w), m), "incomplete lower verification")


def lower_absolute(table, w, lo, d):
    """Use the absolute values of the minors to test all extrapolation norms."""
    n, m, _ = table
    count = 0
    for B, C, p, M in all_charts(*table):
        gram = weighted_sum(M, [w[i] for i in C])
        # (d²−lo²) diag(w_B) − lo² |Z|ᵀ diag(w_C) |Z| > 0.
        mat = [
            [
                (w[i] * p * p * (d * d - lo * lo) if i == j else 0)
                - lo * lo * gram[a][b]
                for b, j in enumerate(B)
            ]
            for a, i in enumerate(B)
        ]
        need(positive(mat), f"absolute test {B}")
        count += 1
    need(count == comb(n, m), "incomplete absolute verification")


def dual(rows, contacts):
    n, m = len(rows), len(rows[0])
    partial = [0] * n
    total = [0] * n
    need(type(contacts) is list and contacts, "dual contacts")
    for rec in contacts:
        need(type(rec) is list and len(rec) == 3, "expected [block, mass, test]")
        B, weight, x = rec
        need(
            type(B) is list
            and len(B) == m
            and all(type(i) is int and 0 <= i < n for i in B)
            and B == sorted(set(B)),
            "bad dual block",
        )
        need(type(weight) is int and weight > 0 and vector(x, m), "dual mass or test")
        for i, a in enumerate(rows):
            value = weight * sum(t * z for t, z in zip(a, x, strict=True)) ** 2
            total[i] += value
            if i in B:
                partial[i] += value
    need(all(total), "uncovered coordinate")
    return total, partial


def verify(r):
    need(
        type(r) is dict
        and r.keys() == {"format", "rows", "weights", "lo", "hi", "den", "contacts"}
        and r["format"] == "bw-scale-v1",
        "format",
    )
    rows = r["rows"]
    table = data(rows)
    n, m, _ = table
    w = r["weights"]
    need(weights(w, n), "positive integer weights")
    l, h, d = r["lo"], r["hi"], r["den"]
    need(all(type(t) is int for t in [l, h, d]) and 0 < l < h <= d, "bounds")
    total, partial = dual(rows, r["contacts"])
    need(
        all(h * h * t > d * d * p for t, p in zip(total, partial, strict=True)),
        "dual upper",
    )
    squared_lower(rows, w, l, d)
    lower_absolute(table, w, l, d)
    return f"m={m}, {comb(n, m)} blocks twice, {len(r['contacts'])} dual tests, {l}/{d} < best Parseval score < {h}/{d}"


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", nargs="+", type=Path)
    p.add_argument(
        "--sources", type=Path, help="compare each source with matching file name"
    )
    args = p.parse_args()
    for f in args.files:
        r = read(f)
        if args.sources:
            need(
                json.dumps(read(args.sources / f.name)["rows"])
                == json.dumps(r["rows"]),
                "wrong row order or coordinates",
            )
        print(f, verify(r), flush=True)
