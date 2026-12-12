"""Optimize the raw error count for the last seven layers of rank18.

All positions of the two 8-cubes and the remaining inputs are free.
The same calculation at widths 6 and 10 is checked directly.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb
from pathlib import Path
import subprocess
import tempfile

from projections import apply, errors, masks, read, require
from rigidity import recursive, schedules
from transfer import network
from weights import one_word

ROOT = Path(__file__).resolve().parent


def blocks(d):
    m = 1 << d
    programs = []
    for layers in schedules(d):
        if recursive(layers, set(range(m))):
            programs.append(tuple(tuple(r) for r in layers))
    totals = [Counter(one_word(x, m, q) for x in range(1 << m)) for q in programs]
    words = sorted(totals[0])
    require(all(sorted(row) == words for row in totals), "different cube images")
    # A sorted input is fixed pointwise. A subset must therefore precede
    # its strict supersets. Normalize the order of singleton labels.
    orders = []
    for p in permutations(range(m)):
        if not all(p[x] < p[x | 1 << i] for i in range(d)
                   for x in range(m) if not x >> i & 1):
            continue
        if any(p[1 << i] > p[1 << (i+1)] for i in range(d-1)):
            continue
        orders.append(p)
    require((len(programs), len(orders)) == {1: (1, 1), 2: (2, 1), 3: (12, 8)}[d],
            "missing schedules or placements")
    lines = []
    for row in totals:
        lines.append(" ".join(str(row[x]) for x in words))
    for p in orders:
        moved = [sum((x >> i & 1) << p[i] for i in range(m)) for x in words]
        lines.append(" ".join(map(str, moved)))
    return programs, orders, len(words), lines


def realize(n, programs, orders, paired, a, b, i, j, u, v):
    """Expand a split, two linear extensions and two schedules on the actual wires."""
    left = [k for k in range(n) if a >> k & 1]
    right = [k for k in range(n) if b >> k & 1]
    extra = tuple(k for k in range(n) if not (a | b) >> k & 1)
    require(len(extra) == 2 and not a & b, "wrong split")

    def expand(group, pos, schedule, t):
        return tuple((group[orders[pos][x]], group[orders[pos][y]])
                     for x, y in programs[schedule][t])

    return tuple(expand(left, i, u, t) + expand(right, j, v, t) +
                 ((extra,) if paired and t == 0 else ()) for t in range(len(programs[0])))


def direct(n, tail, programs, orders, paired):
    """Through width ten the normalized linear extension is unique."""
    m = n//2-1
    require(len(orders) == 1, "control size")
    tally = Counter()
    for left in combinations(range(n), m):
        a = sum(1 << i for i in left)
        for right in combinations([i for i in range(n) if i not in left], m):
            b = sum(1 << i for i in right)
            if a >= b:
                continue
            for u, v in product(range(len(programs)), repeat=2):
                prefix = realize(n, programs, orders, paired, a, b, 0, 0, u, v)
                tally[errors(apply(prefix+tail, masks(n))).bit_count()] += 1
    return min(tally), tally[min(tally)]


def evaluate(binary, n, tail, cap, paired):
    m = n//2-1
    programs, orders, size, data = blocks(m.bit_length()-1)
    failed = errors(apply(tail, masks(n))).to_bytes(1 << (n-3), "little")
    data.append(" ".join(str(failed[i//8] >> (i % 8) & 1) for i in range(1 << n)))
    head = f"{n} {cap} {size} {len(programs)} {len(orders)} {int(paired)}"
    request = "\n".join([head] + data) + "\n"
    result = subprocess.check_output([str(binary)], input=request, text=True)
    splits, placed, live, best, count, *witness = map(int, result.split())
    require(splits == comb(n, 2)*comb(n-2, m)//2 and placed == splits*len(orders)**2,
            "placement totals")
    if count:
        prefix = realize(n, programs, orders, paired, *witness)
        require(errors(apply(prefix+tail, masks(n))).bit_count() == best, "reported minimum")
    if n <= 10:
        require((best, count) == direct(n, tail, programs, orders, paired),
                "small control mismatch")
    elif paired:
        require((best, count, live) == (104, 9, 1) and witness[:4] == [255, 65280, 0, 0],
                "unexpected minimizing placement")
    else:
        require(count == live == 0, "competitive placement with two idle wires")
    print(n, "wires,", placed, "placements, paired", paired,
          "minimum" if count else "strictly above", best, "winners", count, flush=True)


def audit():
    work = ROOT/".build"
    work.mkdir(exist_ok=True)
    with tempfile.NamedTemporaryFile(dir=work, prefix="placements-", delete=False) as pending:
        binary = Path(pending.name)
    try:
        subprocess.run(["c++", "-std=c++17", "-O3", str(ROOT/"placements.cpp"),
                        "-o", str(binary)], check=True)
        for n, d in ((6, 1), (10, 2)):
            for cut in (d, d+1):
                for paired in (False, True):
                    evaluate(binary, n, read(n)[cut:], 1 << n, paired)
        for paired in (False, True):
            evaluate(binary, 18, network("rank18", 18, 11)[3:10], 104, paired)
    finally:
        binary.unlink(missing_ok=True)


if __name__ == "__main__":
    audit()
