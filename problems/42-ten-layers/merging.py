"""Merge three or more independently sorted lists in at most five layers.

A type is a nondecreasing tuple of positive lengths. Columns are consecutive
and in ascending order within each list. The output is in the original order.
"""
from functools import lru_cache
from itertools import combinations, product
from math import prod
from pathlib import Path

from check import parse_rows
from projections import apply, errors, matchings, require
from suffix import Formula, chain, relabel, window

ROOT = Path(__file__).resolve().parent
# The two frontiers for each depth are ordered lexicographically.
MAXIMAL = {
    2: (),
    3: ((1, 1, 1, 1),),
    4: ((1, 1, 1, 3), (1, 1, 2, 2), (1, 1, 6), (1, 2, 5), (2, 2, 4)),
    5: ((1, 1, 1, 1, 1, 1), (1, 1, 1, 1, 4), (1, 1, 1, 2, 3), (1, 1, 1, 9),
        (1, 1, 2, 2, 2), (1, 1, 2, 6), (1, 1, 3, 5), (1, 1, 4, 4), (1, 1, 14),
        (1, 2, 2, 4), (1, 2, 13), (1, 3, 9), (1, 4, 7), (1, 5, 6), (2, 2, 12),
        (2, 3, 7), (2, 4, 6), (2, 5, 5), (3, 3, 4)),
}
MINIMAL = {
    2: ((1, 1, 1),),
    3: ((1, 1, 3), (1, 2, 2)),
    4: ((1, 1, 1, 1, 1), (1, 1, 1, 4), (1, 1, 7), (1, 2, 2, 2), (1, 2, 6),
        (1, 3, 3), (2, 2, 5)),
    5: ((1, 1, 1, 1, 1, 2), (1, 1, 1, 1, 5), (1, 1, 1, 2, 4), (1, 1, 1, 10),
        (1, 1, 2, 7), (1, 1, 3, 6), (1, 1, 4, 5), (1, 1, 15), (1, 2, 2, 5),
        (1, 2, 3, 3), (1, 2, 14), (1, 3, 10), (1, 4, 8), (1, 5, 7), (1, 6, 6),
        (2, 2, 2, 3), (2, 2, 13), (2, 3, 8), (2, 4, 7), (2, 5, 6), (3, 3, 5),
        (3, 4, 4)),
}
CASES = {f"Lists{h}-{j}": (h, items)
         for h, types in MINIMAL.items() for j, items in enumerate(types, 1)}


def partitions(n, first=1):
    if not n:
        yield ()
    for k in range(first, n+1):
        for tail in partitions(n-k, k):
            yield (k,)+tail


def validate(key):
    require(len(key) >= 3 and 1 <= key[0] and tuple(sorted(key)) == key, "invalid lengths")


@lru_cache(150000)
def packs(small, big):
    """Can parts in big be assigned to meet all the demands in small?"""
    if not small:
        return True
    if len(small) > len(big) or sum(small) > sum(big):
        return False
    if len(small) == len(big):
        return all(a <= b for a, b in zip(small, big))
    # Any unneeded part can be assigned arbitrarily. Try all demands
    # for the next part, sorting the remaining positive demands.
    for i, k in enumerate(small):
        if i and small[i-1] == k:
            continue
        left = small[:i]+small[i+1:]
        if k > big[-1]:
            left = tuple(sorted(left+(k-big[-1],)))
        if packs(left, big[:-1]):
            return True
    return False


def direct_packs(small, big):
    for assign in product(range(len(small)), repeat=len(big)):
        sizes = [0]*len(small)
        for j, k in zip(assign, big):
            sizes[j] += k
        if all(x >= y for x, y in zip(sizes, small)):
            return True
    return False


def words(key):
    chamber = {0}
    n = 0
    for k in key:
        chamber = {x | (((1 << k)-(1 << z)) << n) for x in chamber for z in range(k+1)}
        n += k
    require(len(chamber) == prod(k+1 for k in key), "list word count")
    return chamber


def build(n, h, domain):
    order = chain(domain, n)
    tests = relabel(domain, order)
    f = Formula(n, h)
    for x in sorted(tests, key=lambda x: (window(x, n)[1]-window(x, n)[0], x)):
        f.add_word(x)
    return f, order, len(tests)


def instance(name):
    h, key = CASES[name]
    return build(sum(key), h, words(key))


def answer(h, key):
    yes = any(packs(key, t) for t in MAXIMAL[h])
    no = any(packs(t, key) for t in MINIMAL[h])
    require(yes != no, f"gap or overlap at {h}, {key}")
    return yes


def controls():
    samples = [key for n in range(3, 7) for key in partitions(n)
               if len(key) >= 3]
    for u in samples:
        for v in samples:
            require(packs(u, v) == direct_packs(u, v), "packing control")
    # Check every pair and triple of layers on small domains.
    for key in samples:
        n = sum(key)
        if n > 5:
            continue
        V = sorted(words(key))
        columns = [sum(((x >> j) & 1) << i for i, x in enumerate(V)) for j in range(n)]
        M = list(matchings(range(n)))
        for h in (2, 3):
            can = any(not errors(apply(rows, columns)) for rows in product(M, repeat=h))
            require(can == answer(h, key), f"direct merge test at {key}, {h}")


def audit():
    controls()
    expect = {(h, k) for h, L in MAXIMAL.items() for k in L}
    source = ROOT/"networks"/"merge-lists.txt"
    for line in source.read_text(encoding="ascii").splitlines():
        label, *rows = line.split("|")
        h, *parts = map(int, label.split())
        k = tuple(parts)
        require((h, k) in expect, "unexpected or repeated merger")
        expect.remove((h, k))
        tail = parse_rows(rows, sum(k), h)
        for x in words(k):
            values = [(x >> i) & 1 for i in range(sum(k))]
            require(apply(tail, values) == sorted(values), f"bad merger {k}")
    require(not expect, "missing merger")

    for h in range(2, 6):
        limit = (1 << (h-1)) + 1
        for f in (MAXIMAL[h], MINIMAL[h]):
            require(f == tuple(sorted(set(f))), "frontier ordering")
            for v in f:
                validate(v)
                require(sum(v) <= limit, "excess length in table")
            for a, b in combinations(f, 2):
                require(not packs(a, b) and not packs(b, a), "comparable frontier entries")
        count = good = 0
        for n in range(3, limit+1):
            for key in partitions(n):
                if len(key) >= 3:
                    count += 1
                    value = answer(h, key)
                    require(not value or n < limit, "boundary still possible")
                    good += value
        print(f"Merge depth {h}, {count} types through {limit}, {good} feasible, "
              f"{len(MAXIMAL[h])} maximal and {len(MINIMAL[h])} minimal obstructions.",
              flush=True)


if __name__ == "__main__":
    audit()
