"""Make tables of absolute integer minors. Optionally truncate binary digits."""

import argparse
from records import read_file
from itertools import combinations
from pathlib import Path
from math import gcd
import lift


def determinant(rows):
    a = [list(r) for r in rows]
    n = len(a)
    previous = sign = 1
    for k in range(n - 1):
        pivot = next((i for i in range(k, n) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[pivot], a[k] = a[k], a[pivot]
            sign *= -1
        u = a[k][k]
        for i in range(k + 1, n):
            t = a[i][k]
            for j in range(k + 1, n):
                value, rem = divmod(u * a[i][j] - t * a[k][j], previous)
                lift.need(rem == 0, "nonexact determinant division")
                a[i][j] = value
        previous = u
    return sign * a[-1][-1] if n else 1


def truncate(z, bits):
    if bits is None:
        return z
    shift = max(z.bit_length() - bits, 0)
    return (z >> shift) << shift


def make(rows, rank, bits=None):
    lift.need(type(rows) is list and len(rows) >= 4, "rows")
    n = len(rows)
    width = n if rank == "flag" else rank
    lift.need(type(width) is int and 1 <= width <= n, "columns")
    lift.need(bits is None or (type(bits) is int and bits > 0), "precision")
    lift.need(
        all(
            type(v) is list and len(v) == width and all(type(x) is int for x in v)
            for v in rows
        ),
        "integer directions",
    )
    sizes = range(n + 1) if rank == "flag" else [rank]
    layers = {}
    for r in sizes:
        vals = [
            abs(determinant([rows[i][:r] for i in S]))
            for S in combinations(range(n), r)
        ]
        lift.need(min(vals) > 0, f"singular at size {r}")
        g = gcd(*vals)
        layers[str(r)] = [truncate(z // g, bits) for z in vals]
    obj = {"version": "absolute-1", "n": n, "rank": rank, "layers": layers}
    lift.read(obj)
    return obj


def from_record(c, bits=None):
    """Take the supplied integer rows, before any individual row scaling."""
    lift.need(type(c) is dict and "rows" in c, "integer row record")
    rank = c.get("rank")
    rows = c["rows"]
    if c.get("format") == "bw-direction-v1":
        lift.need(
            type(rows) is list and rows and type(rows[0]) is list, "direction rows"
        )
        width = len(rows[0])
        lift.need(
            "rank" not in c or (type(rank) is int and rank == width),
            "inconsistent rank",
        )
        rank = width
    return make(rows, rank, bits)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", type=Path)
    p.add_argument("output", type=Path)
    p.add_argument("--bits", type=int)
    a = p.parse_args()
    c = read_file(a.source)
    obj = from_record(c, a.bits)
    summary = lift.certify(obj)[-1]
    lift.write_once(a.output, obj)
    print(summary)
