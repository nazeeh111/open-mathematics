"""Exact finite distance and reciprocal volume tests after Parseval whitening."""

import argparse
import json
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path

from profile_frames import bits, check, masks, squared_minors


def analyze(rows, threshold=Fraction(1), digits=12):
    """At each level h measure r >= a and jumps from r <= a/2 to r >= a."""
    check(
        type(threshold) in (Fraction, int) and threshold > 0,
        "positive rational threshold",
    )
    check(type(digits) is int and digits > 0, "positive decimal precision")
    p = squared_minors(rows)
    n = len(rows)
    m = (n + 1) // 2
    den = 10**digits
    scale = 10**5 * (m + 1) * den
    u, v = threshold.numerator, threshold.denominator
    high_factor = u * u
    low_factor = m * v * v
    records = {}
    sums = {}

    def divide(num, hi_num, q, hi_q):
        return [den * num // hi_q, -(-den * hi_num // q)]

    for h in range(1, m + 1):
        d = m - h
        size = comb(n, d)
        terms = [0] * (d + 1)
        weights = [0] * (d + 1)
        restored = weighted = 0
        for k in masks(n, d):
            w = isqrt(scale**2 * p[0] // p[k])
            count = 0
            jumps = 0
            for j in bits(k):
                before = high_factor * p[k ^ j]
                count += low_factor * p[k] >= before
                if 4 * low_factor * p[k] <= before:
                    for i in bits(k ^ j):
                        jumps += low_factor * p[k ^ i] >= high_factor * p[k ^ i ^ j]
            weights[count] += w
            terms[count] += 1
            restored += jumps
            weighted += w * jumps
        total = sum(weights)
        check(sum(terms) == size and total >= scale * size, "level counts")
        sums[h] = (total, size)
        if d:
            data = {
                "sets": size,
                "count_histogram": terms,
                "mass_histogram": [
                    divide(w, w + t, total, total + size)
                    for w, t in zip(weights, terms, strict=True)
                ],
            }
            if d >= 2:
                pairs = d * (d - 1)
                data["restored_triples"] = restored
                data["restored_probability"] = divide(
                    weighted, weighted + restored, pairs * total, pairs * (total + size)
                )
            records[str(h)] = data
    ratios = {}
    for h in range(1, m - 1):
        high, k = sums[h + 2]
        base, s = sums[h]
        ratios[str(h)] = divide(
            m * s * high, m * s * (high + k), h * k * base, h * k * (base + s)
        )
    return {
        "format": "bw-deletion-v1",
        "rows": rows,
        "threshold": [u, v],
        "den": den,
        "levels": records,
        "ratios": ratios,
    }


def run(path, threshold, digits, save):
    obj = json.loads(path.read_text())
    check(
        obj.get("format")
        in ("integer-directions", "bw-direction-v1", "bw-parseval-profile-v1"),
        "directions",
    )
    rec = analyze(obj["rows"], threshold, digits)
    raw = json.dumps(rec, indent=2) + "\n"
    if not save:
        print(raw, end="")
    elif save.exists():
        check(save.read_bytes() == raw.encode(), "different existing record")
        print("Reproduced", save)
    else:
        with save.open("x", encoding="utf-8") as f:
            f.write(raw)
        print("Wrote", save)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path", type=Path)
    p.add_argument("--threshold", type=Fraction, default=Fraction(1))
    p.add_argument("--digits", type=int, default=12)
    p.add_argument("--save", type=Path)
    run(**vars(p.parse_args()))
