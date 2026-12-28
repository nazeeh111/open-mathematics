"""Enclose the largest spectral tail over square blocks of unit rows.

Input is a bw-direction-v1 record, including a bracket for the score.
Only Python integer and rational arithmetic is used. Print one JSON
object per input. Row labels start at zero. See audit_tail.py for an
independent check of the reported bounds and witness.
"""
import argparse
import json
from fractions import Fraction as F
from itertools import combinations
from math import comb
from pathlib import Path


def require(test, message):
    if not test:
        raise ValueError(message)


def positive_det(matrix):
    """Determinant by exact elimination. Return zero if a leading test fails."""
    prev = 1
    a = [r[:] for r in matrix]
    for k, row in enumerate(a):
        x = row[k]
        if x <= 0:
            return 0
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                num = x * a[i][j] - a[i][k] * row[j]
                a[i][j], rem = divmod(num, prev)
                require(not rem, "inexact division")
        prev = x
    return prev


def shifted(block, q):
    """Clear the lengths in the normalized Gram minus q times the identity."""
    return [[v * (q.denominator - (q.numerator if i == j else 0))
             for j, v in enumerate(row)] for i, row in enumerate(block)]


def resolvent(block, q):
    a = shifted(block, q)
    det = positive_det(a)
    require(det > 0, "lower bound fails on a block")
    total = 0
    for k, row in enumerate(block):
        minor = [r[:k] + r[k + 1:] for i, r in enumerate(a) if i != k]
        c = positive_det(minor)
        require(c > 0, "cofactor of a positive definite matrix")
        total += row[k] * c
    return F(q.numerator * total, det)


def exceeds(block, q, total, threshold):
    """Does the sum with the smallest eigenvalue omitted exceed threshold?"""
    if total <= threshold:
        return False
    return positive_det(shifted(block, q + q / (total - threshold))) > 0


def certify(record, digits=6):
    require(type(digits) is int and digits > 0, "positive number of digits")
    require(type(record) is dict and record.get("format") == "bw-direction-v1", "input")
    x = record["rows"]
    require(type(x) is list and len(x) >= 3 and len(x) % 2 == 1, "row count")
    n, m = len(x), (len(x) + 1) // 2
    require(all(type(r) is list and len(r) == m and all(type(t) is int for t in r)
                and any(r) for r in x), "nonzero integer rows")
    a, b, den = record["lo"], record["hi"], record["den"]
    require(all(type(t) is int for t in (a, b, den)) and den > 0 and 0 < a < b,
            "score interval")
    witness = record["witness"]
    require(type(witness) is list and len(witness) == m
            and all(type(i) is int and 0 <= i < n for i in witness)
            and witness == sorted(set(witness)), "witness")
    gram = [[sum(u * v for u, v in zip(r, s, strict=True)) for r in x] for s in x]

    def block(ids):
        return [[gram[i][j] for j in ids] for i in ids]

    z = F(a, den) ** 2
    require(not positive_det(shifted(block(witness), F(b, den) ** 2)), "upper bound")
    scale = 10**digits
    grid = 1000 * scale
    best = 0
    where = None
    count = 0
    for ids in combinations(range(n), m):
        count += 1
        h = block(ids)
        total = resolvent(h, z)

        def test(k):
            return exceeds(h, z, total, F(k, grid))

        if not test(best):
            continue
        where = list(ids)
        high = max(best + 1, grid)
        while test(high):
            high *= 2
        while high - best > 1:
            mid = (best + high) // 2
            if test(mid):
                best = mid
            else:
                high = mid
    require(count == comb(n, m) and where is not None, "coverage")
    # Bound the increase in the tail as z increases to the true score squared.
    u = F(best + 1, grid)
    factor = F(b, a) ** 2
    require((factor - 1) * u < 1, "refine the score interval")
    upper = scale * u * factor / (1 - (factor - 1) * u)
    return {"format": "bw-tail-v1", "dimension": m, "blocks": count, "witness": where,
            "lo": best // 1000, "hi": -(-upper.numerator // upper.denominator), "den": scale}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("inputs", type=Path, nargs="+")
    p.add_argument("--digits", type=int, default=6)
    args = p.parse_args()
    for f in args.inputs:
        print(json.dumps(certify(json.loads(f.read_bytes()), args.digits)), flush=True)
