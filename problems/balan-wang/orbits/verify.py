"""Verify scores and an upper bound for every row scaling and invertible right map.

Python integers suffice. Each input or output row represents the corresponding
unit vector. The upper witness is a positive mixture of block/direction pairs.
"""

import argparse
import json
import sys
from math import prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "design"))
from certify import verify as direct_score


def need(test, message):
    if not test:
        raise ValueError(message)


def vector(r, m):
    return type(r) is list and len(r) == m and all(type(x) is int for x in r) and any(r)


def multiply(rows, g):
    return [
        [
            sum(x * y for x, y in zip(row, col, strict=True))
            for col in zip(*g, strict=True)
        ]
        for row in rows
    ]


def weighted_sum(rows, b):
    m = len(rows[0])
    return [
        [sum(v * r[i] * r[j] for r, v in zip(rows, b, strict=True)) for j in range(m)]
        for i in range(m)
    ]


def positive(a):
    # Fraction-free elimination with no permutations, testing Sylvester's criterion.
    p = 1
    for i in range(len(a)):
        t = a[i][i]
        if t <= 0:
            return False
        for j in range(i + 1, len(a)):
            for k in range(j, len(a)):
                u, r = divmod(t * a[j][k] - a[i][j] * a[i][k], p)
                need(not r, "inexact division")
                a[j][k] = u
        p = t
    return True


def ingredients(rows, contacts, full=False):
    n, m = len(rows), len(rows[0])
    need(type(contacts) is list and len(contacts) > 0, "contact list")
    coeff = [0] * n
    vectors = []
    weights = []
    for pair in contacts:
        need(
            type(pair) is list and len(pair) == 3, "expected [block, weight, direction]"
        )
        I, q, x = pair
        need(
            type(I) is list
            and len(I) == (n if full else m)
            and all(type(i) is int and 0 <= i < n for i in I)
            and I == sorted(set(I)),
            "bad block",
        )
        need(type(q) is int and q > 0 and vector(x, m), "bad weight or direction")
        weights.append(q)
        vectors.append(x)
        for i in I:
            coeff[i] += q * sum(v * z for v, z in zip(rows[i], x, strict=True)) ** 2
    squares = [sum(x * x for x in r) ** 2 for r in rows]
    need(all(squares), "zero output row")
    scale = prod(squares)
    S = weighted_sum(vectors, weights)
    T = weighted_sum(
        rows, [c * (scale // d) for c, d in zip(coeff, squares, strict=True)]
    )
    return scale, S, T


def upper(data, bound, den):
    scale, S, T = data
    return positive(
        [
            [
                bound * bound * scale * u - den * den * v
                for u, v in zip(a, b, strict=True)
            ]
            for a, b in zip(S, T, strict=True)
        ]
    )


def certificate(rows, record, key):
    obj = record[key]
    need(type(obj) is list and len(obj) == 3, "expected [lower,upper,block]")
    lo, hi, I = obj
    return {
        "format": "bw-direction-v1",
        "rows": rows,
        "lo": lo,
        "hi": hi,
        "witness": I,
        "den": record["den"],
    }


def verify(r):
    fields = {"format", "rows", "map", "den", "before", "after", "contacts", "upper"}
    need(
        type(r) is dict and r.keys() == fields and r["format"] == "bw-orbit-v1",
        "format",
    )
    A, G = r["rows"], r["map"]
    first = direct_score(certificate(A, r, "before"))
    m = len(A[0])
    need(type(G) is list and len(G) == m and all(vector(x, m) for x in G), "map")
    C = multiply(A, G)
    second = direct_score(certificate(C, r, "after"))
    # The positive lower bound on the transformed blocks implies G invertible.
    u, d = r["upper"], r["den"]
    need(type(u) is int and u > max(r["before"][0], r["after"][0]), "invalid upper")
    need(upper(ingredients(C, r["contacts"]), u, d), "upper certificate failed")
    return f"{first}\n{second}\nprojective optimum < {u}/{d}, {len(r['contacts'])} contacts"


def read(path):
    def distinct(pairs):
        obj = dict(pairs)
        need(len(obj) == len(pairs), "duplicate key")
        return obj

    return json.loads(path.read_bytes(), object_pairs_hook=distinct)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", nargs="+", type=Path)
    p.add_argument(
        "--source", type=Path, help="also compare the supplied row directions"
    )
    args = p.parse_args()
    for path in args.files:
        r = read(path)
        if args.source:
            original = read(args.source)["rows"]
            need(json.dumps(original) == json.dumps(r["rows"]), "source mismatch")
        print(path, verify(r), flush=True)
