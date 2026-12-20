#!/usr/bin/env python3
"""Concrete products and continuations from Theorem 12.1.

The swapped-product negative control and the example from node 202
were proposed in the independent reviews. The large comparison below
expands the factors of node 191 into ordinary ten-letter words.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
import json
from math import comb
from pathlib import Path

if not __debug__:
    raise RuntimeError("assertions required")
ROOT = Path(__file__).resolve().parents[1]
plan = json.loads((ROOT / "matching/recombined-plan.json").read_bytes())
ref = plan["refinement"]
nodes = ref["nodes"]
atoms = plan["atoms"] | ref["additional"]


def letters(x):
    assert 0 <= x < 7**5
    a, b, c, d, e = [x // 7**j % 7 for j in range(5)]
    return a, (2-c) % 7, e, b, (2-d) % 7


def apart(x, y):
    return any(a is not None and b is not None and (a-b) % 7 in (2, 3, 4, 5)
               for a, b in zip(x, y, strict=True))


def leaf(i):
    return atoms[nodes[i]]


def contacts(i, j):
    return [(x, y) for x, y in product(leaf(i), leaf(j)) if not apart(letters(x), letters(y))]


def terms(i):
    for a, b in nodes[i]:
        for x, y in product(leaf(a), leaf(b)):
            yield letters(x) + letters(y)


def index(words):
    """One bit per word. Intersect ten lists of confusable symbols."""
    n = (len(words) + 7) // 8
    buf = [[bytearray(n) for _ in range(7)] for _ in range(10)]
    for j, word in enumerate(words):
        assert len(word) == 10
        for k, a in enumerate(word):
            buf[k][a][j // 8] |= 1 << (j % 8)
    near = []
    for slot in buf:
        mask = [int.from_bytes(col, "little") for col in slot]
        near.append([mask[x-1] | mask[x] | mask[(x+1) % 7] for x in range(7)])

    def hits(w):
        match = near[0][w[0]]
        for k in range(1, 10):
            match &= near[k][w[k]]
            if not match:
                break
        return match

    return hits


def products():
    assert nodes[171] == [[3, 167], [167, 7]]
    assert nodes[191] == [[3, 171], [167, 85]]
    bad = contacts(3, 167)
    assert bad == [(6110, 6494), (13677, 15685)] and not contacts(167, 7)
    for a, b in bad:
        # With the erroneous second product (167,3), the two swapped
        # words belong to different summands and fail to separate.
        assert a in leaf(3) and b in leaf(167)
        assert not apart(letters(a) + letters(b), letters(b) + letters(a))
    left = list(terms(171))
    assert len(left) == 12236
    hits = index(left)
    assert all(hits(w) == 1 << j for j, w in enumerate(left))
    num = 0
    for w in terms(85):
        assert not hits(w)
        num += 1
    assert num == 105709
    print("Swapped-product contacts", bad)
    print("Within 171", comb(len(left), 2), "between 171 and 85", len(left) * num)


def continuation():
    assert ref["roots"][1]["X"] == 202
    assert nodes[202] == [[14, 167], [-1, 2], [8, 7], [0, 0]]

    def first(i):
        return letters(leaf(i)[0]) if i >= 0 else (None,) * (-5*i)

    parts = [first(a) + first(b) for a, b in nodes[202]]
    assert all(apart(a, b) for a, b in combinations(parts, 2))
    used = [10 - p.count(None) for p in parts]
    assert used == [10, 5, 10, 10]

    @cache
    def size(d):
        return 1 if d < 10 else sum(size(d-n) for n in used)

    def paths(d):
        if d < 10:
            yield (), (0,) * d
            return
        for i, n in enumerate(used):
            for history, w in paths(d-n):
                suffix = iter(w)
                start = tuple(next(suffix) if a is None else a for a in parts[i])
                yield (i, *history), start + tuple(suffix)

    for d, count in [(10, 4), (17, 7), (24, 19), (37, 217)]:
        decoded = list(paths(d))
        assert len(decoded) == len({w for h, w in decoded}) == size(d) == count
        levels = Counter()
        for (s, x), (t, y) in combinations(decoded, 2):
            coords = list(range(d))
            for k, (i, j) in enumerate(zip(s, t)):
                if i != j:
                    assert any(a is not None and b is not None and (a-b) % 7 in (2, 3, 4, 5)
                               and x[coords[l]] == a and y[coords[l]] == b
                               for l, (a, b) in enumerate(zip(parts[i], parts[j], strict=True)))
                    levels[k] += 1
                    break
                coords = [c for h, c in enumerate(coords) if h >= 10 or parts[i][h] is None]
            else:
                raise AssertionError("unexpected prefix")
        assert levels.total() == comb(count, 2)
        print("Length", d, "words", count, "pairs by common prefix", dict(sorted(levels.items())))
    assert levels[5] == 6


if __name__ == "__main__":
    products()
    continuation()
    print("PASS product and continuation examples")
