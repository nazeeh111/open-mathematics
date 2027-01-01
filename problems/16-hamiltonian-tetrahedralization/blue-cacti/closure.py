"""Closure checks for rooted strips, bridge outputs, and two-arm joins."""

from collections import defaultdict
from functools import cache
from itertools import product

from profiles import (
    TRI,
    I,
    J,
    P,
    R,
    alphabet,
    bases,
    bridge,
    cells,
    concat,
    fold,
    fuse,
    inverse_tests,
    join_mask,
)


def insert(row, v):
    if any(x & v == x for x in row):
        return False
    row[:] = [x for x in row if x & v != v]
    row.append(v)
    return True


def minima(items):
    row = []
    for t in sorted(set(items), key=int.bit_count):
        insert(row, t)
    return sorted(row)


def language(k2, safe):
    """Enumerate prefixes. Test closure of the retained rows at the end."""
    k, t = bases()
    assert all(any(x & v == x for x in k) for v in k2)
    demand = inverse_tests()
    assert all(all(x & v for x in demand[2]) for v in safe)
    assert all(all(x & v for x in demand[3]) for v in t)
    alphabet0 = alphabet()
    letters = [
        (m, c, ty == "a", 0 if ty == "a" else 2 if ty == "b" else 1)
        for ty, c, m in alphabet0
    ]
    queue = []
    rows = defaultdict(list)
    tested = set()

    def put(m, n, last, h):
        if (m, n, last, h) in tested:
            return
        tested.add((m, n, last, h))
        if insert(rows[n, last, h], m):
            queue.append((m, n, last, h))

    def onwards(m, n, last, h):
        for x in [I, P]:
            u = concat(m, x)
            for v, c, tooth, heavy in letters:
                if x == I and last and tooth:
                    continue
                yield concat(u, v), min(n + c, 4), tooth, min(h + heavy, 2)

    for z in letters:
        put(*z)
    for z in queue:
        if z[0] in rows[z[1:]]:
            for item in onwards(*z):
                put(*item)
    print("Rows", sorted((idx, len(t)) for idx, t in rows.items()), flush=True)

    @cache
    def covered(v, n, last, h):
        return any(x & v == x for x in rows[n, last, h])

    assert all(covered(*z) for z in letters)
    count = 0
    results = defaultdict(list)
    for (n, last, h), row in rows.items():
        for m in row:
            for z in onwards(m, n, last, h):
                assert covered(*z)
                count += 1
            if not h:
                continue
            v = join_mask(m, bridge)
            if n >= 3:
                assert any(x & v == x for x in k)
                if h == 2:
                    assert all(x & v for x in demand[2])
            if n >= 4 and h == 2:
                assert join_mask(m, fold) == 2**20 - 1
            for w in range(2, n + 1):
                insert(results[w], m)
    print(
        "Prefix tests",
        count,
        "mixed arms",
        [len(results[j]) for j in (2, 3, 4)],
        flush=True,
    )
    return results


def bands():
    k, t = bases()

    def powers(a):
        out = [I]
        for i in range(6):
            out.append(concat(out[-1], a))
        assert out[3] == out[6]
        return out[:-1]

    right = powers(concat(P, J))
    left = powers(concat(J, P))

    @cache
    def count(m):
        return len(
            {
                p
                for r, b in product(cells(m), TRI)
                if (p := fuse("ABCDE", ("pABqCD", r), ("pqE", b))) and len(p) == 2
            }
        )

    for c, letters in ((2, k + [R]), (3, t)):
        hist = defaultdict(int)
        for v in letters:
            for i, j in product([I, P], repeat=2):
                u = concat(concat(i, v), j)
                for n, a in enumerate(right):
                    for l, b in enumerate(left):
                        if n + l + c < 3:
                            continue
                        hist[count(concat(concat(a, u), b))] += 1
        assert not hist.get(0)
        print("Capped", c, sum(hist.values()), dict(sorted(hist.items())), flush=True)
    assert all(count(concat(v, P)) for v in right[1:])
