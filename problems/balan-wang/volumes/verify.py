"""Independent checks on every restriction. No import of the search routine."""

import argparse
import json
import sys
from itertools import combinations
from math import comb, isqrt, lcm, prod
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "crowding"))
from verify_profile import check_score, exact_div, integer, require


def determinant(matrix):
    """Absolute integer determinant by row-pivoted fraction-free elimination."""
    rows = [r[:] for r in matrix]
    last = 1
    while len(rows) > 1:
        k = next((i for i, r in enumerate(rows) if r[0]), None)
        if k is None:
            return 0
        rows[k], rows[0] = rows[0], rows[k]
        a = rows[0][0]
        rows = [
            [
                exact_div(a * x - b * r[0], last)
                for x, b in zip(r[1:], rows[0][1:], strict=True)
            ]
            for r in rows[1:]
        ]
        last = a
    return abs(rows[0][0])


def local(x, raw_input, i=None, j=None):
    """Integer coordinates on the restriction with the original row factors."""
    kept = [k for k in range(len(x)) if k not in (i, j)]
    norms = [sum(v * v for v in x[k]) for k in kept]
    if raw_input:
        norms = [1] * len(kept)
    if i is None:
        return x, norms
    u = x[i]
    a = next(k for k, v in enumerate(u) if v)
    sub = [
        [u[a] * x[k][l] - u[l] * x[k][a] for l in range(len(u)) if l != a] for k in kept
    ]
    return sub, norms


def test_case(x, norms, rec, den):
    n, d = len(x), len(x[0])
    scale = lcm(*norms)
    grams = [
        [[s * t * (scale // q) for t in row] for s in row]
        for row, q in zip(x, norms, strict=True)
    ]
    gram = [[sum(g[i][j] for g in grams) for j in range(d)] for i in range(d)]
    low = rec["lo"]
    require(integer(low), "score numerator")
    check_score(
        {
            "lo": low,
            "hi": low + 1,
            "den": den,
            "witness": rec["witness"],
            "blocks": comb(n, d),
        },
        grams,
        gram,
    )

    # Directly sum maximal squared determinants over all supersets of each
    # subset whose reciprocal volume contributes to one of the two ratios.
    sums = {}
    total = 0
    for index in combinations(range(n), d):
        z = determinant([x[i] for i in index])
        require(z > 0, "singular")
        w = z * z * prod(norms[j] for j in range(n) if j not in index)
        total += w
        for h in range(1, 5):
            for tup in combinations(index, d - h):
                sums[tup] = sums.get(tup, 0) + w

    unit = 10**11 * (d + 1) * den
    values = [0] * 5
    for key, s in sums.items():
        a = total * unit**2
        t = isqrt(a // s)
        require(t * t * s <= a < (t + 1) ** 2 * s, "square root")
        values[d - len(key)] += t
    counts = [comb(n, d - h) for h in range(5)]
    require(len(sums) == sum(counts[1:]), "subset coverage")
    rr = rec["ratios"]
    require(type(rr) is list and len(rr) == 2, "two ratios")
    for h, r in enumerate(rr, 1):
        require(type(r) is list and len(r) == 2 and all(integer(a) for a in r), "ratio")
        lo, hi = r
        require(0 <= lo <= hi <= lo + 2, "width")
        bottom, top = values[h], values[h + 2]
        a, b = counts[h], counts[h + 2]
        require(
            lo * h * b * (bottom + a) <= den * d * a * top
            and hi * h * b * bottom >= den * d * a * (top + b),
            "ratio endpoint",
        )


def same(a, b):
    return json.dumps(a, sort_keys=True, allow_nan=False) == json.dumps(
        b, sort_keys=True, allow_nan=False
    )


def verify(rec):
    require(rec["format"] in ("bw-restrictions-v1", "bw-restrictions-raw-v1"), "format")
    raw_input = rec["format"] == "bw-restrictions-raw-v1"
    rows = rec["rows"]
    require(type(rows) is list and len(rows) >= 9 and len(rows) % 2 == 1, "row count")
    n = len(rows)
    d = (n + 1) // 2
    require(
        all(
            type(row) is list
            and len(row) == d
            and all(integer(x) for x in row)
            and any(row)
            for row in rows
        ),
        "input rows",
    )
    den = rec["den"]
    require(integer(den) and den > 0, "denominator")
    test_case(*local(rows, raw_input), rec["initial"], den)
    cases = rec["cases"]
    pairs = [(i, j) for i in range(n) for j in range(n) if i != j]
    require(type(cases) is list and len(cases) == len(pairs), "ordered cases")
    best = -1
    winners = []
    gaps = []
    for (i, j), z in zip(pairs, cases, strict=True):
        require(same([i, j], [z["pivot"], z["omit"]]), "case order")
        test_case(*local(rows, raw_input, i, j), z, den)
        if z["lo"] > best:
            best = z["lo"]
            winners = []
        if z["lo"] == best:
            winners.append([i, j])
        first, second = z["ratios"]
        gaps.append((second[0] - first[1], second[1] - first[0]))
    require(same(winners, rec["top_bin"]), "top bin")
    require(same([min(v) for v in zip(*gaps)], rec["minimum_gap"]), "minimum gap")
    require(same([max(v) for v in zip(*gaps)], rec["maximum_gap"]), "maximum gap")
    return f"m={d} verified {len(cases)} ordered restrictions, {comb(n, d) + len(cases) * comb(n - 2, d - 1)} square blocks, maximum score in ({best},{best + 1}]/{den}, top bin {winners}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", nargs="+", type=Path)
    for p in parser.parse_args().paths:
        print(p, verify(json.loads(p.read_text())), flush=True)
