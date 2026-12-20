#!/usr/bin/env python3
"""Recompute the interface table with Burnside's lemma, using integers."""
from collections import Counter
from functools import cache
from itertools import combinations_with_replacement as multisets, product
from math import factorial
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions are required.")


def types(n, start=1):
    """Cycle lengths of permutations of n columns with a possible fixed point."""
    if n == 0:
        yield ()
    for i in range(start, n+1):
        if i <= 3:
            for rest in types(n-i, i):
                yield (i,)+rest
    # A cycle longer than three forces a whole column to be zero.


def weight(n, sizes):
    z = 1
    for i, k in Counter(sizes).items():
        z *= i**k * factorial(k)
    return factorial(n)//z


@cache
def fixed(rows, cycles):
    """Each row is (size, spare, has_met_triple). Columns of size three come first."""
    if not cycles:
        assert not any(x[1] for x in rows)
        return 1
    size, copies = cycles[0]
    count = 0
    for labels in multisets(range(len(rows)), size):
        if any(rows[i][1] < copies for i in labels):
            continue
        used = Counter(labels)
        if any(copies*k > rows[i][1] for i, k in used.items()):
            continue
        if size == 2 and len(used) == 1:
            row, _, locked = rows[labels[0]]
            if row == 2 or locked:
                continue
        if size == 3 and len(used) == 2:
            (i, _), (j, _) = used.most_common()
            if rows[i][0] == 2 and rows[j][0] == 3:
                continue
        after = tuple(sorted((r, free-copies*used[i], lock or (size == 3 and i in used))
                             for i, (r, free, lock) in enumerate(rows)))
        count += fixed(after, cycles[1:])
    return count


def counts(left, right):
    p, q = right
    x, y = left
    rows = tuple([(2, 2, False)]*x + [(3, 3, False)]*y)
    total = 0
    for S, T in product(types(p), types(q)):
        cycles = tuple([(3, i) for i in reversed(T)] + [(2, i) for i in reversed(S)])
        total += weight(p, S)*weight(q, T)*fixed(rows, cycles)
    a, r = divmod(total, factorial(p)*factorial(q))
    assert r == 0
    return a, fixed(rows, ((3, 1),)*q + ((2, 1),)*p)


if __name__ == "__main__":
    shapes = [(8, 0), (5, 2), (2, 4)]
    log = (Path(__file__).parent/"split-audit.txt").read_text().splitlines()
    for (i, left), (j, right) in product(enumerate(shapes), repeat=2):
        a, b = counts(left, right)
        row = 3*i+j
        assert log[row].startswith(f"{i}->{j} maps {a} ")
        assert log[row+9].split() == ["ordered", str(i), "->", str(j), str(b)]
        print(sum(left), sum(right), a, b)
