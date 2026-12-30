"""Independent integer verifier for a row scaling and its projective upper bound.

Use one primitive vector in each null line of m-1 rows. No minors table,
floating point work, search routine or external package is used.
"""
import argparse
from itertools import combinations
from fractions import Fraction
import json
from math import comb, gcd, isqrt, lcm
from pathlib import Path


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def read(path):
    def build(items):
        obj = {}
        for k, v in items:
            check(k not in obj, "duplicate key")
            obj[k] = v
        return obj
    return json.loads(Path(path).read_bytes(), object_pairs_hook=build)


def reduce_row(r):
    g = gcd(*r)
    check(g != 0, "dependent rows")
    return [v//g for v in r]


def normal(block):
    """Exact elimination, allowing any of the coordinates to be free."""
    m = len(block)+1
    rows = [reduce_row(v) for v in block]
    pivots = []
    for j in range(m):
        k = len(pivots)
        idx = next((u for u in range(k, m-1) if rows[u][j]), None)
        if idx is None:
            continue
        rows[k], rows[idx] = rows[idx], rows[k]
        pivots.append(j)
        a = rows[k]
        for u in range(k+1, m-1):
            b = rows[u]
            if b[j]:
                rows[u] = reduce_row([a[j]*x-b[j]*y for x, y in zip(b, a, strict=True)])
    check(len(pivots) == m-1, "nullspace dimension")
    free, = set(range(m))-set(pivots)
    z = [0]*m
    z[free] = 1
    for j, r in reversed(list(zip(pivots, rows, strict=True))):
        v = -sum(a*b for a, b in zip(r, z, strict=True))
        z = [r[j]*t for t in z]
        z[j] = v
        z = reduce_row(z)
    return z


def validate(A):
    check(type(A) is list and A and type(A[0]) is list, "matrix")
    n, m = len(A), len(A[0])
    check(m >= 2 and n >= 2*m-1 and all(type(r) is list and len(r) == m and
          all(type(x) is int for x in r) for r in A), "shape or entries")
    return n, m


def readings(A):
    n, m = validate(A)
    for J in combinations(range(n), m-1):
        z = normal([A[i] for i in J])
        r = [sum(a*b for a, b in zip(row, z, strict=True))**2 for row in A]
        check(tuple(i for i, t in enumerate(r) if not t) == J, "unexpected zero")
        yield J, r


def validate_weights(w, n):
    check(type(w) is list and len(w) == n and all(type(k) is int and k > 0 for k in w),
          "row weights")


def assess(A, w, paths=None):
    n, m = validate(A)
    validate_weights(w, n)
    per_label = [Fraction(2)]*n
    witness = [None]*n
    count = 0
    for J, r in readings(A) if paths is None else paths:
        total = sum(t*a for t, a in zip(w, r, strict=True))
        for i, val in enumerate(r):
            if not val:
                continue
            count += 1
            y = per_label[i]
            if w[i]*val*y.denominator < y.numerator*total:
                per_label[i] = Fraction(w[i]*val, total)
                witness[i] = (J, i)
    check(count == m*comb(n, m) and None not in witness, "missing constraints")
    return min(per_label), max(per_label), witness, count


def audit(record, source=None, *, digits=None):
    check(type(record) is dict and record.keys() ==
          {"rows", "weights", "lo", "hi", "den", "format"} and
          record["format"] == "bw-sum-v1", "record shape")
    A = record["rows"]
    validate(A)
    if source is not None:
        validate(source)
        check(source == A, "source")
    lo, hi, den = (record[k] for k in ("lo", "hi", "den"))
    check(all(type(z) is int for z in (lo, hi, den)) and 0 < lo <= hi <= den,
          "integer interval")
    if digits is not None:
        check(den == 10**digits and hi-lo <= 1, "insufficient precision")
    active, ceiling, _, count = assess(A, record["weights"])
    check(Fraction(lo, den)**2 <= active, "candidate lower bound")
    check(ceiling <= Fraction(hi, den)**2, "class upper bound")
    return count


def baseline(A):
    """Scale the original rows to length one before taking orthonormal columns."""
    r = [sum(x*x for x in v) for v in A]
    z = lcm(*r)
    return [z//v for v in r]


def bracket(v, digits):
    # Enclose sqrt(v) without a rounding-mode assumption.
    den = 10**digits
    k = isqrt(int(den**2*v))
    return k, k+int(k*k != v*den**2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("files", nargs="+", type=Path)
    parser.add_argument("--sources", type=Path, help="directory with same-named inputs")
    parser.add_argument("--digits", type=int)
    args = parser.parse_args()
    total = 0
    for path in args.files:
        src = read(args.sources/path.name)["rows"] if args.sources else None
        obj = read(path)
        count = audit(obj, src, digits=args.digits)
        total += count
        print(path.name, count, "verified", flush=True)
    print(total, "label and block checks")
