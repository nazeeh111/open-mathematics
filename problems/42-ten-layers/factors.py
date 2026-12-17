"""Connected components after four layers. All bit positions are zero-based internally."""
from collections import Counter
from itertools import combinations, product
from pathlib import Path

from catalogue import relabel
from check import parse_rows
from components import shape
from covers import words
from projections import apply, masks, matchings, require, sorts
from transfer import network

ROOT = Path(__file__).resolve().parent
TESTS = {"SixBlock": 18}


def rank_control():
    """Try all second and third matchings and all possible single fourth outputs."""
    for n, depth, expected in ((4, 3, (10, 2, 2, 10)), (5, 4, (480, 9, 0, 9, 480)),
                               (6, 4, (3660, 12, 0, 0, 12, 3660))):
        x = apply([tuple((2*i, 2*i+1) for i in range(n//2))], masks(n))
        targets = [sum(1 << w for w in range(1 << n) if w.bit_count() >= n-i)
                   for i in range(n)]
        tally = [0]*n
        for rows in product(matchings(range(n)), repeat=depth-2):
            z = apply(rows, x)
            values = set(z)
            for a, b in combinations(z, 2):
                values.update((a & b, a | b))
            for j, t in enumerate(targets):
                tally[j] += int(t in values)
        require(tuple(tally) == expected, "rank test on short prefixes")


def partitions(n, bound, start=1):
    if n == 0:
        yield ()
    for k in range(start, min(n, bound)+1):
        for tail in partitions(n-k, bound, k):
            yield (k,)+tail


def grouped(parts, limit):
    parts = list(parts)
    while len(parts) >= 2 and parts[0]+parts[1] <= limit:
        parts = sorted([parts[0]+parts[1]] + parts[2:])
    return tuple(parts)


def choices(m):
    c = set(shape(m, ""))
    if m == 5:
        return (c | {20}, c | {26})
    if m == 6:
        return (c | {52}, c | {40, 58})
    require(1 <= m <= 4, "unexpected factor")
    return (c,)


def domain(parts, indices):
    words_out, shift = {0}, 0
    for m, index in zip(parts, indices, strict=True):
        term = choices(m)[index]
        words_out = {x | (y << shift) for x in words_out for y in term}
        shift += m
    require(shift == 18, "bad product width")
    return words_out


def factors():
    all_parts = list(partitions(18, 6))
    reduced = {grouped(x, 6) for x in all_parts}
    require(len(all_parts) == 199 and reduced == {
        (2, 5, 5, 6), (3, 4, 5, 6), (3, 5, 5, 5),
        (4, 4, 4, 6), (4, 4, 5, 5), (6, 6, 6)}, "missing partition")
    wanted = set()
    for parts in reduced:
        for idx in product(*(range(len(choices(n))) for n in parts)):
            if all(parts[i] != parts[i+1] or idx[i] <= idx[i+1] for i in range(len(idx)-1)):
                wanted.add((parts, idx))
    require(len(wanted) == 23, "wrong number of products")
    sources = {tag: words(tag, 18) for tag in ("Cells", "ProductC", "SixBlock")}
    chain = shape(6, "")
    b = choices(6)[1]
    require(sources["SixBlock"] == {x | (y << 6) | (z << 12)
                                    for x, y, z in product(chain, chain, b)},
            "wrong 441-word test")
    totals = Counter()
    text = (ROOT/"proofs/factor-links.txt").read_text(encoding="ascii")
    for row in text.splitlines():
        if row.startswith("#"):
            continue
        left, right, tag, flip, *dest = row.split()
        parts, idx = tuple(map(int, left)), tuple(map(int, right))
        require((parts, idx) in wanted, "unexpected or repeated factor tuple")
        wanted.remove((parts, idx))
        target = domain(parts, idx)
        source = relabel(sources[tag], [int(x)-1 for x in dest], int(flip))
        require(source <= target, "invalid product embedding")
        totals[tag] += 1
    require(not wanted, "uncovered component product")
    print("Four layers with largest component at most six, 199 partitions, 23 products.",
          dict(totals), flush=True)


def sharp():
    # Six + six + six remains disconnected after four layers.
    line = (ROOT/"networks/cell-tails.txt").read_text(encoding="ascii").splitlines()[0]
    q = network("cells18", 18, 11)[:3] + tuple(map(tuple, parse_rows(line.split("|"), 18, 8)))
    require(sorts(18, q) and all(i//6 == j//6 for row in q[:4] for i, j in row),
            "bad 6+6+6 upper witness")


def audit():
    rank_control()
    factors()
    sharp()


if __name__ == "__main__":
    audit()
