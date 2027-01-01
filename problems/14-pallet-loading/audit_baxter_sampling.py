"""Exact rectangle partitions of vacancy patterns before and after sampling.

The search has no tile divisibilities or reflex-vertex bound. At a horizontal
cut it remembers exactly which open rectangles can still continue upward.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product

from audit_baxter_grids import require


@lru_cache(None)
def row_splits(width, row):
    if not row:
        return (frozenset(),)
    out = []
    x = (row & -row).bit_length() - 1
    for r in range(x + 1, width + 1):
        interval = ((1 << (r - x)) - 1) << x
        if interval & row != interval:
            break
        out.extend(p | {(x, r)} for p in row_splits(width, row ^ interval))
    return tuple(out)


def optimum(rows, width):
    dp = {frozenset(): 0}
    for row in rows:
        dp = {
            new: min(total + len(new - old) for old, total in dp.items())
            for new in row_splits(width, row)
        }
    return min(dp.values())


def table(k, s, t, pairs):
    W = k * (s + 1) + 1
    H = k * (t + 1) + 1
    rows = [(1 << W) - 1] * H
    for v in range(t):
        for u in range(s):
            for i, j in enumerate(pairs[v * s + u]):
                x = j * (s + 1) + 1 + u
                y = i * (t + 1) + 1 + v
                rows[y] ^= 1 << x
    return rows, W


def main():
    stats = Counter()
    for k, s, t in (
        (1, 1, 1),
        (2, 1, 1),
        (3, 1, 1),
        (4, 1, 1),
        (2, 2, 2),
        (2, 2, 3),
        (3, 1, 2),
        (3, 1, 3),
    ):
        for words in product(permutations(range(k)), repeat=s * t):
            rows, w = table(k, s, t, words)
            n = optimum(rows, w)
            require(
                n >= 3 * k + 1 and (n == 3 * k + 1) == (len(set(words)) == 1),
                k,
                s,
                t,
                words,
                n,
            )
            stats["partitions tested"] += 1
            stats["equality" if n == 3 * k + 1 else "strict"] += 1
            stats["maximum excess"] = max(stats["maximum excess"], n - 3 * k - 1)
        print(k, s, t, dict(stats), flush=True)
    print("PASS")


if __name__ == "__main__":
    main()
