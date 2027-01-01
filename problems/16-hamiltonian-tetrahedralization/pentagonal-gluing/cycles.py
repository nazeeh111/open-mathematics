"""The boundary of the opening has five sides in order A B C D E."""

from collections import defaultdict
from functools import cache
from itertools import product

from tracks import (SIX, X, L, W, COLUMN, glue, multiply, planar, subset,
                    indices, trace)


ALL = frozenset(planar("01234")) - {""}
assert len(ALL) == 20


def zero(leaves, columns):
    return glue(
        "ABCDE", ("acbdA", leaves[0]), ("cedf", columns[0]),
        ("egfhB", leaves[1]), ("gihj", columns[1]),
        ("ikjlC", leaves[2]), ("kmln", columns[2]),
        ("monpD", leaves[3]), ("oqpr", columns[3]),
        ("qsrtE", leaves[4]), ("satb", columns[4]))


@cache
def tail1(leaves, columns):
    i, j, k, last = columns
    return glue("cdabCDE", ("cudv", i), ("uwvxC", leaves[0]),
                ("wyxz", j), ("yrzsD", leaves[1]), ("rtsn", k),
                ("thnoE", leaves[2]), ("haob", last))


@cache
def tail2(leaf, j, k):
    return glue("taybE", ("tuyv", j), ("uwvxE", leaf), ("waxb", k))


@cache
def first(tail):
    return {w: sum(1 << j for j, u in enumerate(SIX)
                   if w in glue("ABCDE", ("abAcdB", (u,)), ("cdabCDE", tail)))
            for w in ALL}


@cache
def second(tail):
    """At each target and left matching record every possible right matching."""
    rows = {w: [0] * len(SIX) for w in ALL}
    for x, a in enumerate(SIX):
        for y, b in enumerate(SIX):
            if ("3" in a) != ("0" in b) or ("4" in a) != ("1" in b):
                continue
            for c in tail:
                w = trace("ABCDE", (("abAqgB", a), ("qgCtyD", b), ("taybE", c)))
                if w:
                    rows[w][x] |= 1 << y
    return {w: tuple(row) for w, row in rows.items()}


def partners(v, row):
    mask = 0
    for i in indices(v):
        mask |= row[i]
    return mask


def one(minimal, leaves, bits):
    rows = first(tail1(leaves, tuple(X[b] for b in bits)))
    for m in minimal:
        for w, accept in rows.items():
            if not accept & m:
                yield (m,), w


def two(minimal, leaf, bits):
    i, j, k = bits
    for w, row in second(tail2(leaf, X[j], X[k])).items():
        failed = {}
        for m in minimal:
            a = partners(multiply(m, COLUMN[i]), row)
            if a not in failed:
                failed[a] = [v for v in minimal if not (v & a)]
            for v in failed[a]:
                yield (m, v), w


def screens(minimal):
    failures = defaultdict(set)
    for b in range(3):
        n = 5 - 2*b
        wide = 0
        for leaves in product((L, W), repeat=n):
            for bits in product(range(2), repeat=n+b):
                if any(leaves[j] == leaves[j+1] == L and not bits[b+j]
                       for j in range(n-1)):
                    continue
                if b == 0 and leaves[0] == leaves[-1] == L and not bits[-1]:
                    continue
                if W in leaves:
                    wide += 1
                if b == 0:
                    out = zero(leaves, tuple(X[i] for i in bits))
                    if W in leaves:
                        assert out == ALL, (leaves, bits, ALL - out)
                    else:
                        failures[bits, ()].update(ALL - out)
                    continue
                if b == 1:
                    missing = one(minimal, leaves, bits)
                else:
                    missing = two(minimal, leaves[0], bits)
                for row, w in missing:
                    assert W not in leaves, (b, bits, leaves, row, w)
                    failures[bits, row].add(w)
        print("Blue neighbors", b, "with a wide station", wide, "minimal tuples",
              sum(len(row) == b for _, row in failures), flush=True)
    assert [sum(len(row) == b for _, row in failures) for b in range(3)] == [1, 72, 20]
    return failures


def refine(minimal, heavy, cases):
    """A failure must also fail with any chosen smaller table in each slot."""
    bad = screens(minimal)
    involved = {v for _, row in bad for v in row}
    # Prefer an uninvolved representative if one exists.
    order = sorted(minimal, key=lambda v: v in involved)
    extensions = defaultdict(list)
    for value in set(cases) | set(heavy):
        lower = next(v for v in order if subset(v, value))
        if lower in involved:
            extensions[lower].append(value)
    result = defaultdict(set)
    for (bits, row), targets in bad.items():
        b = len(row)
        if b == 0:
            result[bits, ()].update(targets)
            continue
        if b == 1:
            rows = first(tail1((L,)*3, tuple(X[i] for i in bits)))
        else:
            rows = second(tail2(L, X[bits[1]], X[bits[2]]))
        for vals in product(*(extensions[m] for m in row)):
            a = vals[0]
            for w in targets:
                if b == 1:
                    ok = a & rows[w]
                else:
                    ok = vals[1] & partners(multiply(a, COLUMN[bits[0]]), rows[w])
                if ok:
                    continue
                assert not set(heavy).intersection(vals), (bits, vals, w)
                for pair in product(*(cases[m] for m in vals)):
                    result[bits, pair].add(w)
    for b in range(3):
        side = [v for (_, row), v in result.items() if len(row) == b]
        print("Refined", b, len(side), "demands", sum(map(len, side)), flush=True)
    return result
