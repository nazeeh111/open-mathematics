"""Replay the supplied 39 comparisons using exchanges and squared minors.

The comparison program works with the signal Gram matrices. Here we
work in a basis of signed readings. The row norm is obtained by
summing volumes, independently of the leave-one-out determinant.
"""
import csv
from fractions import Fraction as Q
from math import comb, lcm, prod
from pathlib import Path

from equalize import read, shape, verify
from check_extrapolation import minors, exchange, require

HERE = Path(__file__).resolve().parent
LABELS = ("unit first", "Euclidean weights", "sum weights")
CASES = ("random-3", "random-4", "free-4", "fourier-4", "random-5", "free-5",
         "fourier-5", "free-6", "random-6", "random-7", "free-7", "fourier-7", "paley-7")
HEADER = ["case", "candidate", "den", "blocks", "R", "sum", "euclidean",
          "capped_sum", "capped_euclidean", "witness"]


def definite(a):
    """Check a symmetric form by elimination without using the original determinant code."""
    while a:
        h = a[0][0]
        if h <= 0:
            return False
        from math import gcd
        b = [[h*y-x[0]*z for y, z in zip(x[1:], a[0][1:], strict=True)] for x in a[1:]]
        g = gcd(*(u for row in b for u in row)) or 1
        a = [[t//g for t in row] for row in b]
    return True


def projection(p, w):
    diagonal = [0]*len(w)
    mass = 0
    for block, v in p.items():
        term = v*v*prod(w[i] for i in block)
        mass += term
        for i in block:
            diagonal[i] += term
    return Q(max(diagonal), mass)


def interval(value, den, squared):
    t = int(value)
    require(0 < t < den and t*t <= squared*den**2 <= (t+1)**2, "scalar comparison")


def check_row(rows, p, w, record):
    n, m = shape(rows)
    require(type(w) is list and len(w) == n and
            all(type(i) is int and i > 0 for i in w), "positive weights")
    den = int(record["den"])
    require(den == 10**9 and int(record["blocks"]) == len(p) == comb(n, m), "coverage")
    witness = tuple(map(int, record["witness"].split()))
    require(witness in p, "witness")
    radius = projection(p, w)
    interval(record["R"], den, radius)
    thresholds = [int(record["euclidean"]), int(record["capped_euclidean"])]
    require(all(0 < j < den for j in thresholds), "thresholds")
    lower = max(Q(thresholds[0]**2, den**2), Q(thresholds[1]**2, den**2)*radius)
    upper = min(Q((thresholds[0]+1)**2, den**2), Q((thresholds[1]+1)**2, den**2)*radius)
    best = Q(1)
    for B, v in p.items():
        C = sorted(set(range(n))-set(B))
        z = [[(-1)**sum(min(i, j) < k < max(i, j) for k in B)*
              p[exchange(B, i, j)] for i in B] for j in C]
        diag = [w[i]*v*v for i in B]
        outside = [[sum(w[j]*r[h]*r[k] for r, j in zip(z, C, strict=True))
                    for k in range(m)] for h in range(m)]
        best = min(best, *(Q(t, t+outside[k][k]) for k, t in enumerate(diag)))

        def above(q):
            a, b = q.numerator, q.denominator
            return definite([[((b-a)*diag[k] if k == h else 0)-a*outside[k][h]
                              for h in range(m)] for k in range(m)])

        require(above(lower), "lower block comparison")
        if B == witness:
            require(not above(upper), "upper block comparison")
    interval(record["sum"], den, best)
    interval(record["capped_sum"], den, best/radius)


def run(table, sources, competitors, records):
    with table.open(newline="") as f:
        reader = csv.DictReader(f)
        data = list(reader)
        require(reader.fieldnames == HEADER and all(set(d) == set(HEADER) for d in data),
                "CSV fields")
    require([(r['case'], r['candidate']) for r in data] ==
            [(c, l) for c in CASES for l in LABELS], "rows or order")
    count = 0
    for idx, key in enumerate(CASES):
        path = key+".json"
        rows = read(sources/path)["rows"]
        shape(rows)
        record = read(records/path)
        verify(record, rows)
        rival = read(competitors/path)
        shape(rival["rows"])
        require(rows == rival["rows"], "reference directions")
        p = minors(rows)
        lengths = [sum(z*z for z in r) for r in rows]
        scale = lcm(*lengths)
        initial = [scale//q for q in lengths]
        for j, w in enumerate([initial, rival["weights"], record["weights"]]):
            check_row(rows, p, w, data[3*idx+j])
            count += len(p)
        print(key, 3*len(p), flush=True)
    print(f"Verified {len(data)} rows across {count} blocks.")


if __name__ == "__main__":
    run(HERE/"weights.csv", HERE.parent/"orbits/unit", HERE.parent/"orbits/scale", HERE/"weights")
