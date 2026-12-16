#!/usr/bin/env python3
"""Direct interval exact covers independent of the graph and period proof."""
import collections
from math import gcd
import re
from windows import rows, read, occupied, orientations

# These entries transcribe the table in the interval theorem.
TABLE = {
    9: {"010": (1, 0, 6), "011": (6, 0, 1), "100": (6, 1, 0), "110": (1, 6, 0)},
    12: {"000": (12, 0, 3), "010": (12, 0, 3), "001": (3, 0, 12), "011": (3, 0, 12),
         "100": (3, 12, 0), "101": (3, 12, 0), "110": (12, 3, 0), "111": (12, 3, 0)}
}


def exact(t, n):
    d = max(t)
    xmask = sum(1 << i for i in t)
    ymask = sum(1 << (d-i) for i in t)
    def dfs(free, x, y):
        if not free:
            yield x, y
            return
        i = (free & -free).bit_length()-1
        a, b = xmask << i, ymask << i
        if free & a == a:
            yield from dfs(free ^ a, x+(i,), y)
        if free & b == b:
            yield from dfs(free ^ b, x, y+(i,))
    return list(dfs((1 << n)-1, (), ()))


def predicted(index, order, w, n, g, s):
    rule = TABLE.get(index, {}).get(order)
    if not rule or s != g*rule[0] or n % (2*w*g):
        return []
    return [tuple(tuple(c+g*z+i for c in range(0, n, 2*w*g) for i in range(g))
                  for z in rule[1:])]


def test(max_tiles=8):
    counts = collections.defaultdict(lambda: [0, 0, 0])
    by_tiles = collections.Counter()
    records = [(i, x["row1"], x["row2"]) for i, x in enumerate(rows(), 1) if i > 1]
    extra = re.findall(r"\\texttt\{([+0-]{27})\}", read("ternary/ternary.tex"))
    assert len(extra) == 4
    for j in range(2):
        records.append((45+j, extra[2*j], extra[2*j+1]))
    for index, f, q in records:
        for order, a, b in orientations(f, q):
            A, B = occupied(a), occupied(b)
            L, w = len(a)-1, len(A)+len(B)
            data = counts[w]
            for g in range(1, max_tiles*w//L+1):
                left = {g*i for i in A}
                right = {g*i for i in B}
                for s in range(1, max_tiles*w-g*L):
                    d = g*L+s
                    t = left | {s+i for i in right}
                    if len(t) < w:
                        continue
                    for k in range(d//w+1, max_tiles+1):
                        n = k*w
                        data[0] += 1
                        data[1] += gcd(g, s) > 1
                        actual = exact(t, n)
                        expect = predicted(index, order, w, n, g, s)
                        assert actual == expect, (index, order, w, n, g, s, actual, expect)
                        if actual:
                            data[2] += 1
                            by_tiles[k] += 1
    print("Exact-cover tests, gcd>1 tests, and successes by weight", dict(counts))
    print("Successes by number of tiles", dict(by_tiles))
    print("Totals", [sum(q) for q in zip(*counts.values())])


if __name__ == "__main__":
    test()
