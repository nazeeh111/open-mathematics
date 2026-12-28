"""Check spectral-tail certificates independently by enclosing every eigenvalue.

Form the characteristic polynomial by expansion, with row norms cleared.
All its roots are real. Descartes' rule applied after a translation counts
the eigenvalues strictly below a given cut, including multiplicities.
No imports from the certificate generator are used.
"""
import argparse
import json
from fractions import Fraction as Q
from itertools import combinations
from math import comb
from pathlib import Path


def check(ok, msg):
    if not ok:
        raise ValueError(msg)


def polynomial(rows):
    # det(H - z D) in ascending powers, H the raw row Gram, D its diagonal.
    n = len(rows)
    dot = [[sum(a * b for a, b in zip(x, y, strict=True)) for x in rows] for y in rows]
    minors = {(): [1]}
    for k in range(n):
        current = {}
        for cols in combinations(range(n), k + 1):
            p = [0] * (k + 2)
            for j, c in enumerate(cols):
                factor = (-1) ** (k + j) * dot[k][c]
                for h, a in enumerate(minors[cols[:j] + cols[j + 1:]]):
                    p[h] += factor * a
                    if k == c:
                        p[h + 1] -= factor * a
            current[cols] = p
        minors = current
    return minors[tuple(range(n))]


def below(coeff, a, b):
    # Signs of the coefficients of P(a/b - x), ignoring zeros.
    # Compute each Taylor coefficient times a positive power of b.
    last = 0
    variations = 0
    zero = False
    for i in range(len(coeff)):
        v = 0
        z = 1
        for j in range(len(coeff) - 1, i - 1, -1):
            v = a * v + coeff[j] * comb(j, i) * z
            z *= b
        if i == 0:
            zero = v == 0
        if v:
            s = (-1) ** i * (1 if v > 0 else -1)
            variations += int(last == -s)
            last = s
    return variations, zero


def spectrum(coeff, scale):
    m = len(coeff) - 1
    # Each normalized row has length one, so all eigenvalues are at most m.
    high = (m + 1) * scale
    check(below(coeff, 0, 1) == (0, False), "singular block")
    check(below(coeff, m + 1, 1) == (m, False), "trace bound")
    lower = [None] * m

    def split(a, b, left, right):
        if left == right:
            return
        if b == a + 1:
            for j in range(left, right):
                lower[j] = a
            return
        cut = (a + b) // 2
        k = below(coeff, cut, scale)[0]
        check(left <= k <= right, "root order")
        split(a, cut, left, k)
        split(cut, b, k, right)

    split(0, high, 0, m)
    return lower


def bracket(rec):
    lo, hi, denominator = (rec[k] for k in ("lo", "hi", "den"))
    check(all(type(x) is int for x in (lo, hi, denominator))
          and 0 <= lo < hi and denominator > 0, "integer endpoints")
    return Q(lo, denominator), Q(hi, denominator)


def audit(frame, claim, bits=44, *, unique=False):
    check(type(bits) is int and bits >= 1, "grid precision")
    check(type(frame) is dict and frame.get("format") == "bw-direction-v1", "frame")
    check(type(claim) is dict and claim.get("format") == "bw-tail-v1", "tail")
    rows = frame["rows"]
    check(type(rows) is list and len(rows) >= 3 and len(rows) % 2 == 1, "size")
    m = (len(rows) + 1) // 2
    check(all(type(r) is list and len(r) == m and any(r)
              and all(type(u) is int for u in r) for r in rows), "integer directions")
    check(type(claim["dimension"]) is int and claim["dimension"] == m, "dimension")
    for rec in frame, claim:
        w = rec["witness"]
        check(type(w) is list and len(w) == m
              and all(type(i) is int and 0 <= i < len(rows) for i in w)
              and w == sorted(set(w)), "invalid witness")
    low, high = bracket(frame)
    check(low > 0, "positive score")
    lower, upper = bracket(claim)
    score_witness, tail_witness = (tuple(t["witness"]) for t in (frame, claim))
    scale = 2**bits
    values = {}
    for ids in combinations(range(len(rows)), m):
        p = polynomial([rows[i] for i in ids])
        check(below(p, low.numerator**2, low.denominator**2) == (0, False),
              "score lower bound")
        if ids == score_witness:
            k, hit = below(p, high.numerator**2, high.denominator**2)
            check(k > 0 or hit, "score upper witness")
        values[ids] = spectrum(p, scale)
    check(type(claim["blocks"]) is int and len(values) == claim["blocks"]
          == comb(len(rows), m), "coverage")
    z = min(x[0] for x in values.values())
    lo = max(low**2 * scale, z)
    hi = min(high**2 * scale, z + 1)
    other = 0
    strict = True
    for ids, ev in values.items():
        check(ev[1] > hi, "increase precision for spectral gap")
        u = sum(Q(hi, lam - hi) for lam in ev[1:])
        check(u <= upper, "tail upper bound")
        strict &= u < Q(scale - hi, scale - hi + ev[0] + 1)
        if ids == tail_witness:
            at = sum(Q(lo, lam + 1 - lo) for lam in ev[1:])
            check(at > lower, "tail lower witness")
        else:
            other = max(other, u)
    if unique:
        check(at > other, "uniqueness not proved")
    return {"dimension": m, "blocks": len(values), "unique": at > other, "strict_cap": strict}


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("claims", type=Path)
    p.add_argument("inputs", type=Path, nargs="+")
    p.add_argument("--bits", type=int, default=44)
    p.add_argument("--unique", action="store_true")
    args = p.parse_args()
    lines = args.claims.read_bytes().splitlines()
    for src, line in zip(args.inputs, lines, strict=True):
        print(src, audit(json.loads(src.read_bytes()), json.loads(line),
                         args.bits, unique=args.unique), flush=True)
