"""All 3**8 partial labeling problems, solved simultaneously by integer bitsets.

Each bit of an integer is one assignment of 0, 1 or * to the eight
logical words. A raw state may move on any of its remaining raw bits.
The two optimizations share no order and never assume consecutive blocks.
"""
from functools import cache
from itertools import product
from collections import Counter
import json

from budget import bits, demand

N = 3**8
EVERY = (1 << N)-1


def initial():
    """Words incompatible with declaring each constant answer."""
    bad = [[0]*8 for _ in range(2)]
    for index, labels in enumerate(product((0, 1, 2), repeat=8)):
        for y, b in enumerate(labels):
            if b < 2:
                bad[1-b][y] |= 1 << index
    return bad


BAD = initial()


@cache
def constants(reach):
    def avoid(collisions):
        block = 0
        for w in bits(reach):
            block |= collisions[w.bit_length()-1]
        return EVERY ^ block
    return avoid(BAD[0]) | avoid(BAD[1])


def any_order(n, emit, tariff, maximum):
    """Rank-at-most sets on the current subcube for limits 0 to maximum."""
    visits = Counter()

    @cache
    def solve(ones, free):
        visits["states"] += 1
        if not free:
            return 1 << emit(ones), (EVERY,)*(maximum+1)
        deg = []
        for i in bits(free):
            x, a = solve(ones, free ^ i)
            y, b = solve(ones | i, free ^ i)
            reach = x | y
            deg.append((tariff[i.bit_length()-1], a, b))
        ok = [constants(reach)]*(maximum+1)
        for price, lo, hi in deg:
            for q in range(1, maximum-price+1):
                ok[q+price] |= (lo[q-1] & hi[q]) | (lo[q] & hi[q-1])
        return reach, tuple(EVERY if z == EVERY else z for z in ok)

    _, possible = solve(0, (1 << n)-1)
    demand(visits["states"] == 3**n, "missed raw state")
    demand(possible[-1] == EVERY, "incomplete rank range")
    demand(all(not a & ~b for a, b in zip(possible, possible[1:])), "rank monotonicity")
    solve.cache_clear()
    return possible


def configuration(names):
    # Each value is evaluated on its own physical block.
    kinds = {"literal": (1, 1, lambda v: v & 1),
             "or": (2, 1, lambda v: v != 0),
             "list": (3, 1, lambda v: v & 1 or v == 6),
             "majority": (3, 2, lambda v: v.bit_count() >= 2),
             "two": (4, 2, lambda v: bool(v & 3 and v & 12)),
             "three": (6, 3, lambda v: bool(v & 3 and v & 12 and v & 48))}
    parts = [kinds[tag] for tag in names]
    n = sum(k for k, _, _ in parts)

    def logical(x):
        value = 0
        for i, (k, _, rule) in enumerate(parts):
            value |= int(rule(x & ((1 << k)-1))) << i
            x >>= k
        return value

    ranks = tuple(r for _, r, _ in parts)
    maximum = max(n, sum(ranks))
    calls = any_order(3, lambda v: v, tuple(r-1 for r in ranks), maximum)
    raw = any_order(n, logical, (0,)*n, maximum)
    stronger = any_order(3, lambda v: v, ranks, maximum+3)
    bad = loose = 0
    for a, b, c in zip(raw, calls, stronger):
        demand(not a & ~b, "partial projection failed")
        bad |= a & ~c
        loose |= b & ~a
    demand(bad, "raw rank charges should be too large")
    amounts = [raw[0].bit_count()] + [(b ^ a).bit_count() for a, b in zip(raw, raw[1:])]
    demand(sum(amounts) == N and amounts[0] == 2**9-1, "wrong rule count")
    # Each dictatorship on slot i costs precisely the declared block rank.
    for i, rank in enumerate(ranks):
        word = sum(((x >> i) & 1) * 3**(7-x) for x in range(8))
        demand((raw[rank] ^ raw[rank-1]) >> word & 1, "wrong block rank")
    return dict(children=names, n=n, histogram=amounts, rules=N, strict=loose.bit_count(),
                overcharged=bad.bit_count(), raw_states=3**n)


def audit():
    families = (("literal",)*3, ("or", "or", "literal"), ("list", "literal", "or"),
                ("majority", "literal", "literal"), ("two", "majority", "literal"),
                ("majority",)*3, ("three", "literal", "literal"))
    return [configuration(a) for a in families]


if __name__ == "__main__":
    print(json.dumps(audit(), sort_keys=True, indent=2))
