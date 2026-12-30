"""Certified comparison of the sum and Euclidean scores.

Each candidate is whitened to orthonormal columns, then compared both
as is and after a common rescaling to maximum row norm one. Output
entries are floors or lower brackets in units of 1/den. The upper
endpoint is always the next integer in those units.
"""
import argparse
import csv
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

from check_equalize import assess, audit, baseline, check, read, readings, validate, validate_weights
from check_extrapolation import determinant

HERE = Path(__file__).resolve().parent


def positive(M):
    """Positive definiteness by signed leading minors with exact division."""
    last = 1
    for k, row in enumerate(M):
        x = row[k]
        if x <= 0:
            return False
        for i in range(k+1, len(M)):
            t = M[i]
            for j in range(i, len(M)):
                a, rem = divmod(x*t[j]-row[i]*row[j], last)
                check(not rem, "nonexact symmetric elimination")
                t[j] = a
        last = x
    return True


def gram(rows, w, ids):
    m = len(rows[0])
    tags = [(rows[i], w[i]) for i in ids]
    return [[sum(weight*u[j]*u[k] for u, weight in tags)
             for j in range(m)] for k in range(m)]


def cap(rows, w):
    """Squared maximum row norm of D A (Aᵀ D² A)^(-1/2)."""
    ids = set(range(len(rows)))
    full = determinant(gram(rows, w, ids))
    check(full > 0, "rank")
    missing = min(determinant(gram(rows, w, ids-{i})) for i in ids)
    check(0 < missing < full, "projection diagonal")
    return Q(full-missing, full)


def score(rows, w, den):
    n, m = validate(rows)
    all_rows = gram(rows, w, range(n))
    high = den+1
    worst = None
    for B in combinations(range(n), m):
        part = gram(rows, w, B)

        def above(t):
            return positive([[den**2*x-t**2*y for x, y in zip(r, s, strict=True)]
                             for r, s in zip(part, all_rows, strict=True)])

        if above(high-1):
            continue
        low, high, worst = 0, high-1, B
        check(high > 0, "singular block")
        while high-low > 1:
            t = (low+high)//2
            if above(t):
                low = t
            else:
                high = t
    check(worst is not None and high > 1, "unresolved score, increase digits")
    return high-1, worst


def floor(v, den):
    return isqrt(int(v*den**2))


def compare(A, w, paths, digits):
    n, m = validate(A)
    validate_weights(w, n)
    den = 10**digits
    r = cap(A, w)
    t, _, _, count = assess(A, w, paths)
    z = 1000*den
    b, witness = score(A, w, z)
    h = floor(Q(b*b, z*z)/r, den)
    check(Q((b+1)**2, z*z) <= Q((h+1)**2, den**2)*r, "ambiguous scaling")
    raw = b//1000
    check((b+1) <= 1000*(raw+1), "ambiguous rounding")
    return dict(den=den, blocks=count//m, R=floor(r, den), sum=floor(t, den),
                euclidean=raw, capped_sum=floor(t/r, den), capped_euclidean=h,
                witness=" ".join(str(i) for i in witness))


def inputs(path, competitor=None):
    rec = read(path)
    audit(rec)
    A = rec["rows"]
    yield A, "unit first", baseline(A)
    if competitor is not None:
        c = read(competitor)
        validate(c["rows"])
        check(A == c["rows"], "competitor labels")
        yield A, "Euclidean weights", c["weights"]
    yield A, "sum weights", rec["weights"]


def records(root, compare_to, digits, names):
    for name in names:
        paths = None
        for A, label, w in inputs(root/name, compare_to/name if compare_to else None):
            if paths is None:
                paths = list(readings(A))
            yield dict(case=Path(name).stem, candidate=label, **compare(A, w, paths, digits))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inputs", type=Path, default=HERE/"weights")
    parser.add_argument("--compare-to", type=Path)
    parser.add_argument("--digits", type=int, default=9)
    parser.add_argument("names", nargs="+")
    opt = parser.parse_args()
    check(1 <= opt.digits <= 100, "digits")
    writer = None
    for row in records(opt.inputs, opt.compare_to, opt.digits, opt.names):
        if not writer:
            writer = csv.DictWriter(sys.stdout, fieldnames=list(row), lineterminator="\n")
            writer.writeheader()
        writer.writerow(row)
        sys.stdout.flush()


if __name__ == "__main__":
    main()
