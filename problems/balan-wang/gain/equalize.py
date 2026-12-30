"""Choose row weights for the optimal sum-error score after whitening.

Input is a JSON object with a 'rows' field of integer directions. Multiply
row i by sqrt(weights[i]) and take any orthonormal basis of the columns.
This is the Parseval convention. The row cap is a separate comparison.
No floating point calculation or external package is used.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt
from pathlib import Path
import json

from check_extrapolation import minors


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(path):
    def unique(items):
        d = dict(items)
        need(len(d) == len(items), "duplicate key")
        return d
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique)


def shape(rows):
    need(type(rows) is list and rows and type(rows[0]) is list, "integer matrix")
    n, m = len(rows), len(rows[0])
    need(m >= 2 and n >= 2*m-1, "at least 2m-1 rows, m >= 2")
    need(all(type(r) is list and len(r) == m and all(type(z) is int for z in r)
             for r in rows), "expected integer entries of equal row length")
    return n, m


def circuits(rows):
    n, m = shape(rows)
    p = minors(rows)
    out = []
    for j in combinations(range(n), m-1):
        out.append(tuple((i, p[tuple(sorted((*j, i)))]**2) for i in range(n) if i not in j))
    return out


def policy(table, w):
    """Maximize after fixing the one nonzero input label in a square block."""
    n = len(w)
    raw = [(0, 1, ()) for _ in w]
    for row in table:
        score = sum(w[i]*a for i, a in row)
        for i, a in row:
            if score*raw[i][1] > raw[i][0]*a:
                raw[i] = score, a, row
    values = [Q(num, den) for num, den, _ in raw]
    ratios = [v/t for v, t in zip(values, w, strict=True)]
    return min(ratios), max(ratios), values, raw


def normalized(values, scale):
    z = Q(scale)/max(values)
    return [max(1, round(y*z)) for y in values]


def accelerate(w, actions, upper, scale):
    """Optional policy step. Every suggestion is retested with all row subsets."""
    n = len(w)
    shift = upper*(1+Q(1, scale))
    matrix = []
    for i, (_, a, row) in enumerate(actions):
        r = [Q(0)]*n
        for j, b in row:
            r[j] = -Q(b, a)
        r[i] += shift
        matrix.append(r+[Q(w[i])])
    # The chosen nonnegative matrix sends w to at most upper*w.
    # The shifted system is nonsingular. Reject any bad pivot.
    for i in range(n):
        row = matrix[i]
        pivot = row[i]
        need(pivot > 0, "nonpositive pivot in suggestion")
        row = matrix[i] = [u/pivot for u in row]
        for j, v in enumerate(matrix):
            if i != j and v[i]:
                matrix[j] = [x-v[i]*y for x, y in zip(v, row, strict=True)]
    solution = [r[-1] for r in matrix]
    need(min(solution) > 0, "nonpositive policy update")
    return normalized(solution, scale)


def floor_root(z):
    return isqrt(z.numerator//z.denominator)


def bounds(lower, upper, den):
    """Inclusive outer endpoints for the best score and for the feasible score."""
    a, b = Q(den**2, 1)/upper, Q(den**2, 1)/lower
    lo, hi = floor_root(a), floor_root(b)
    return lo, hi+int(hi*hi < b)


def verify(obj, source=None):
    need(type(obj) is dict and set(obj) == {"format", "rows", "weights", "lo", "hi", "den"}
         and obj["format"] == "bw-sum-v1", "unexpected record")
    rows, w = obj["rows"], obj["weights"]
    n, m = shape(rows)
    if source is not None:
        shape(source)
        need(rows == source, "wrong source")
    need(type(w) is list and len(w) == n and all(type(x) is int and x>0 for x in w), "weights")
    lo, hi, den = obj["lo"], obj["hi"], obj["den"]
    need(all(type(k) is int for k in (lo, hi, den)) and 0 < lo <= hi <= den, "endpoints")
    table = circuits(rows)
    a, b, _, _ = policy(table, w)
    need(lo*lo*b <= den*den <= hi*hi*a, "failed coordinate bounds")
    return len(table)*(n-m+1)


def optimize(rows, digits=12, steps=80, initial=None):
    n, _ = shape(rows)
    need(type(digits) is int and 1 <= digits <= 100, "digits")
    need(type(steps) is int and steps >= 1, "steps")
    den = 10**digits
    table = circuits(rows)
    w = [1]*n if initial is None else initial
    need(type(w) is list and len(w) == n and all(type(t) is int and t > 0 for t in w),
         "initial weights")
    def evaluate(weights):
        a, b, v, raw = policy(table, weights)
        lo, hi = bounds(a, b, den)
        # Prefer a usable one-unit bracket, then the smallest relative
        # spread. The quotient is independent of rounding to this grid.
        rating = (lo == 0 or hi-lo > 1, b/a)
        return rating, weights, lo, hi, b, v, raw

    current = best = evaluate(w)
    for it in range(steps):
        rating, w, _, _, b, v, raw = current
        if not rating[0]:
            break
        scale = 10**(2*digits+15+it//5)
        proposals = [evaluate(normalized(v, scale))]
        if it % 2 == 0:
            proposals.append(evaluate(accelerate(w, raw, b, scale)))
        current = min(proposals, key=lambda rec: rec[0])
        if current[0] < best[0]:
            best = current
    _, w, lo, hi, _, _, _ = best
    need(lo > 0, "increase --digits or --steps")
    out = dict(format="bw-sum-v1", rows=rows, weights=w, lo=lo, hi=hi, den=den)
    verify(out, rows)
    return out


def run(source, dest, digits, steps, initial=None):
    rows = read(source)["rows"]
    if dest.exists():
        record = read(dest)
        verify(record, rows)
        need(record["den"] == 10**digits, "existing precision differs")
        need(record["hi"]-record["lo"] <= 1,
             "existing interval is wide, use --start with a new destination")
    else:
        prior = None
        if initial:
            old = read(initial)
            verify(old, rows)
            prior = old["weights"]
        record = optimize(rows, digits, steps, prior)
        dest.parent.mkdir(parents=True, exist_ok=True)
        with dest.open("x") as f:
            f.write(json.dumps(record, separators=(",", ":"))+"\n")
    checked = read(dest)
    count = verify(checked, rows)
    need(record == checked, "readback mismatch")
    print(dest.name, count, f"[{checked['lo']},{checked['hi']}] / {checked['den']}", flush=True)
    if checked["hi"]-checked["lo"] > 1:
        raise SystemExit("wider certified bracket saved, use --start FILE with a new output")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("destination", type=Path)
    p.add_argument("--digits", type=int, default=12)
    p.add_argument("--steps", type=int, default=80)
    p.add_argument("--start", type=Path, help="resume a verified certificate")
    a = p.parse_args()
    run(a.source, a.destination, a.digits, a.steps, a.start)
