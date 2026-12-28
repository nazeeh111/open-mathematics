"""Make an exact-arithmetic table for all blocks of a small integer design.

The columns s1,...,sm and tail are rounded only if every point of the
enclosing interval rounds identically. Optional plot coordinates reproduce
Figure 4 for the supplied seven-row design. No numerical package is needed.
"""
import argparse
import csv
from fractions import Fraction as Q
from itertools import combinations
import json
from math import isqrt
from pathlib import Path
import re
import sys

from audit_tail import check, polynomial, spectrum


def decimal_pair(a, b, digits, *, root=False):
    """Enclose the rounded value for [a,b], taking a square root if requested."""
    check(0 <= a <= b, "nonnegative interval")
    unit = 10**digits

    def coarse(x):
        if root:
            return isqrt(int((2*unit)**2 * x))
        return int(2*unit*x)

    i, j = (coarse(x) + 1 for x in (a, b))
    check(i // 2 == j // 2, "uncertain rounding, increase --bits")
    return f"{i//2//unit}.{i//2%unit:0{digits}d}"


def records(frame, *, bits=52, digits=6, plot=False):
    rows = frame["rows"]
    check(type(bits) is int and bits >= 1 and type(digits) is int and digits >= 1, "precision")
    check(frame["format"] == "bw-direction-v1" and type(rows) is list
          and len(rows) >= 3 and len(rows) % 2 == 1, "integer directions")
    m = (len(rows)+1)//2
    check(all(type(r) is list and len(r) == m and any(r)
              and all(type(t) is int for t in r) for r in rows), "invalid row")
    check(not plot or m == 4, "plot scale is specific to the seven-row design")
    base = 2**bits
    roots = {}
    for ids in combinations(range(len(rows)), m):
        p = polynomial([rows[i] for i in ids])
        roots[ids] = spectrum(p, base)
    z = min(vals[0] for vals in roots.values())
    check(z > 0, "insufficient resolution for the smallest root")
    data = []
    for ids, ev in roots.items():
        check(ev[1] > z+1, "increase --bits for the gap to the second root")
        a = sum(Q(z, v+1-z) for v in ev[1:])
        b = sum(Q(z+1, v-z-1) for v in ev[1:])
        row = {"rows": " ".join(str(i) for i in ids)}
        for j, val in enumerate(ev, 1):
            row["s"+str(j)] = decimal_pair(Q(val, base), Q(val+1, base), digits, root=True)
        row["tail"] = decimal_pair(a, b, digits)
        if plot:
            # TikZ x = 20.8 (s1 - .15). First bracket the square root
            # between two adjacent multiples of 2^(-bits).
            x = isqrt(ev[0] * base)
            x1 = isqrt((ev[0]+1) * base) + 1
            row["x"] = decimal_pair(*[Q(104, 5)*(Q(v, base) - Q(3, 20)) for v in (x, x1)], 5)
            row["y"] = decimal_pair(*[35*(v-Q(3, 50)) for v in (a, b)], 5)
        data.append(row)
    return data


def check_plot(data, text):
    pattern = r"\\fill\[sea\] \((\d+\.\d+),(\d+\.\d+)\) circle \(2pt\); % (\d{4})"
    markers = re.findall(pattern, text)
    expected = [(row["x"], row["y"], row["rows"].replace(" ", "")) for row in data]
    check(len(expected) == 35 and markers == expected, "source plot markers")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("frame", type=Path)
    p.add_argument("--bits", type=int, default=52)
    p.add_argument("--digits", type=int, default=6)
    p.add_argument("--check-plot", type=Path, help="check the markers in gain.tex")
    args = p.parse_args()
    out = records(json.loads(args.frame.read_bytes()), bits=args.bits, digits=args.digits,
                  plot=args.check_plot is not None)
    if args.check_plot:
        check_plot(out, args.check_plot.read_text(encoding="utf-8"))
    writer = csv.DictWriter(sys.stdout, fieldnames=list(out[0]), lineterminator="\n")
    writer.writeheader()
    writer.writerows(out)
