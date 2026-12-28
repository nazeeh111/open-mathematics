"""Bracket a score for orthonormalized columns using integer arithmetic.

For a flag, test every prefix rank and every set of that many rows.
For a single rank, test the whole column space. Only the columns' span
at each tested size affects the result.
"""

import argparse
import itertools
from decimal import Decimal
from records import integer_text, read_file, write_once
from pathlib import Path


def insist(ok, why):
    if not ok:
        raise ValueError(why)


def header(rows, target):
    insist(type(rows) is list and len(rows) >= 2, "rows")
    n = len(rows)
    m = n if target == "flag" else target
    insist(type(m) is int and 1 <= m <= n, "rank")
    insist(
        all(
            type(v) is list and len(v) == m and all(type(x) is int for x in v)
            for v in rows
        ),
        "integer entries",
    )
    return n, range(1, n + 1) if target == "flag" else [m]


def gram(rows, r):
    return [[sum(v[i] * v[j] for v in rows) for j in range(r)] for i in range(r)]


def positive(a):
    """Symmetric Schur elimination with exact division by the last minor."""
    n = len(a)
    last = 1
    for k in range(n):
        pivot = a[k][k]
        if pivot <= 0:
            return False
        for i in range(k + 1, n):
            for j in range(i, n):
                q, rem = divmod(pivot * a[i][j] - a[k][i] * a[k][j], last)
                insist(rem == 0, "nonexact Schur step")
                a[i][j] = q
        last = pivot
    return True


def exceeds(part, full, t, d):
    return positive(
        [
            [a * d * d - b * t * t for a, b in zip(row, base, strict=True)]
            for row, base in zip(part, full, strict=True)
        ]
    )


def blocks(rows, target):
    n, ranks = header(rows, target)
    for r in ranks:
        full = gram(rows, r)
        insist(positive([row.copy() for row in full]), "dependent columns")
        for S in itertools.combinations(range(n), r):
            yield S, gram([rows[i] for i in S], r), full


def bracket(rows, target, den=10**12):
    insist(type(den) is int and den > 1, "denominator")
    u = den
    witness = None
    for S, part, full in blocks(rows, target):
        if witness is None:
            witness = S
        if exceeds(part, full, u - 1, den):
            continue
        u -= 1
        insist(u > 0 and exceeds(part, full, 0, den), "singular block")
        low = 0
        while u - low > 1:
            v = (u + low) // 2
            if exceeds(part, full, v, den):
                low = v
            else:
                u = v
        witness = S
    insist(u > 1, "increase the denominator to certify a positive lower bound")
    return {
        "version": "prefix-score-1",
        "rank": target,
        "rows": rows,
        "lo": u - 1,
        "hi": u,
        "den": den,
        "witness": list(witness),
    }


def verify(c):
    insist(
        type(c) is dict
        and set(c) == {"version", "rank", "rows", "lo", "hi", "den", "witness"}
        and c["version"] == "prefix-score-1",
        "score header",
    )
    lo, hi, den = c["lo"], c["hi"], c["den"]
    insist(
        all(type(x) is int for x in (lo, hi, den))
        and 0 < lo < hi <= den
        and hi == lo + 1,
        "consecutive positive endpoints",
    )
    w = c["witness"]
    insist(type(w) is list and all(type(z) is int for z in w), "witness")
    count = 0
    found = False
    for S, part, full in blocks(c["rows"], c["rank"]):
        insist(exceeds(part, full, lo, den), f"lower failed at {S}")
        if list(S) == w:
            insist(not exceeds(part, full, hi, den), "false upper bound")
            found = True
        count += 1
    insist(found, "unknown witness")
    return count


def denominator(token):
    if not token.isascii() or not token.isdigit():
        raise argparse.ArgumentTypeError("positive decimal denominator expected")
    return int(Decimal(token))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("files", nargs="+", type=Path)
    p.add_argument(
        "--make", type=Path, help="make a new bracket from one input with rows and rank"
    )
    p.add_argument("--den", type=denominator, default=10**12)
    a = p.parse_args()
    if a.make and len(a.files) != 1:
        p.error("--make needs one source")
    for f in a.files:
        obj = read_file(f)
        if a.make:
            obj = bracket(obj["rows"], obj["rank"], a.den)
        count = verify(obj)
        if a.make:
            write_once(a.make, obj)
        print(
            f.name,
            count,
            "blocks",
            integer_text(obj["lo"]),
            "< denominator times score <=",
            integer_text(obj["hi"]),
            "denominator",
            integer_text(obj["den"]),
            "upper witness",
            obj["witness"],
            flush=True,
        )
