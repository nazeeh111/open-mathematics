"""Compute the uniform per-channel radius of normalized integer directions.

No floating-point operations. Compare all signs with --all-signs in small
dimensions. Normal execution uses the sign restriction from the paper.
"""

import argparse
import json
from itertools import combinations, product
from math import comb, isqrt
from pathlib import Path


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def ordered_minors(rows, m):
    """Laplace expansion in column k-1 for all k-row sets, ending at k=m."""
    n = len(rows)
    prev = {0: 1}
    for k in range(1, m + 1):
        out = {}
        for s in combinations(range(n), k):
            mask = sum(1 << i for i in s)
            d = 0
            for i in s:
                d = rows[i][k - 1] * prev[mask ^ (1 << i)] - d
            out[mask] = d
        prev = out
    need(len(prev) == comb(n, m) and all(prev.values()), "not full spark")
    return prev


def sign_corner(s, minor, n):
    """The sign of each coordinate of every exterior row, up to a common factor."""
    mask = sum(1 << i for i in s)
    result = None
    for j in range(n):
        if mask & (1 << j):
            continue
        signs = []
        for i in s:
            key = mask ^ (1 << i) ^ (1 << j)
            a, b = sorted((i, j))
            between = (mask >> (a + 1)) & ((1 << (b - a - 1)) - 1)
            sig = (-1 if between.bit_count() % 2 else 1) * (1 if minor[key] > 0 else -1)
            signs.append(sig)
            if result is not None and sig * signs[0] != result[len(signs) - 1]:
                return None
        result = tuple(z * signs[0] for z in signs)
    return result


def inverse(rows):
    """Integer pair U,d with rows @ U = d I. Bareiss elimination on [rows|I]."""
    m = len(rows)
    a = [list(r) + [int(i == j) for j in range(m)] for i, r in enumerate(rows)]
    prev = 1
    for k in range(m):
        p = next((i for i in range(k, m) if a[i][k]), None)
        need(p is not None, "singular")
        a[k], a[p] = a[p], a[k]
        pivot = a[k][k]
        for i, row in enumerate(a):
            if i == k:
                continue
            multiplier = row[k]
            for j in range(2 * m):
                if j == k:
                    continue
                row[j], r = divmod(pivot * row[j] - multiplier * a[k][j], prev)
                need(r == 0, "nonintegral elimination")
            row[k] = 0
        prev = pivot
    u = [r[m:] for r in a]
    need(
        all(
            sum(r[k] * u[k][j] for k in range(m)) == (prev if i == j else 0)
            for i, r in enumerate(rows)
            for j in range(m)
        ),
        "inverse test",
    )
    return u, prev


def one_bound(u, d, rad, sig, scale, den):
    """Integer endpoints enclosing den / norm(X^-1 diag(sqrt(q_i)) sig)."""
    a = b = 0
    for row in u:
        t = sum(i * j * s for i, j, s in zip(row, rad, sig, strict=True))
        err = sum(map(abs, row))
        a += max(0, abs(t) - err) ** 2
        b += (abs(t) + err) ** 2
    need(a > 0, "increase working precision")
    num = (scale * d * den) ** 2
    return isqrt(num // b), 1 + isqrt(num // a)


def radius(rows, digits=12, all_signs=False):
    """Return lo/den <= radius < hi/den, plus a witnessing corner."""
    need(type(rows) is list, "row array")
    n = len(rows)
    need(n >= 3, "need three or more rows")
    need(type(rows[0]) is list, "row format")
    m = len(rows[0])
    need(
        2 <= m < n
        and all(
            type(r) is list
            and len(r) == m
            and any(r)
            and all(type(v) is int for v in r)
            for r in rows
        ),
        "nonzero integer directions",
    )
    need(type(digits) is int and digits > 0, "positive number of decimal places")
    den = 10**digits
    scale = den * 10**20
    rad = [isqrt(sum(v * v for v in r) * scale**2) for r in rows]
    minors = ordered_minors(rows, m)
    low = best = None
    count = tests = 0
    for s in combinations(range(n), m):
        if all_signs:
            corners = ((1,) + tail for tail in product((1, -1), repeat=m - 1))
        else:
            sig = sign_corner(s, minors, n)
            if sig is None:
                continue
            corners = [sig]
        count += 1
        u, d = inverse([rows[i] for i in s])
        r = [rad[i] for i in s]
        for sig in corners:
            tests += 1
            a, b = one_bound(u, d, r, sig, scale, den)
            low = a if low is None else min(low, a)
            item = (b, s, sig)
            if best is None or item < best:
                best = item
    need(low is not None and low > 0, "increase precision or check directions")
    hi, witness, signs = best
    return {
        "lo": low,
        "hi": hi,
        "den": den,
        "witness": list(witness),
        "signs": list(signs),
        "blocks": comb(n, m),
        "tested_blocks": count,
        "tested_corners": tests,
    }


def read(path):
    data = json.loads(Path(path).read_text())
    need(
        data.get("format") in ("bw-direction-v1", "integer-directions"),
        "unsupported frame",
    )
    return data["rows"]


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", type=Path, nargs="+")
    p.add_argument("--digits", type=int, default=12)
    p.add_argument("--all-signs", action="store_true")
    args = p.parse_args()
    for path in args.files:
        print(
            path,
            json.dumps(radius(read(path), args.digits, args.all_signs)),
            flush=True,
        )
