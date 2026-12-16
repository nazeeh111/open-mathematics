"""Verify the printed polygon certificate and regenerate it by independent closure.

Run from any directory with Python 3.10 or later. No third-party dependencies.
All finite sets are constructed here, except for the 79 rows to be checked.
"""

from functools import cache
from itertools import product
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
TYPES = "NARB"
OWNERS = "-XY"
PRICE = dict(N=0, A=1, R=0, B=1)
LIMIT = dict(N=0, A=2, R=2, B=1)
PENDING, CLOSED, OFFER = 1, 2, 3


def read_rows():
    tex = (ROOT / "inner-polygon.tex").read_text(encoding="utf-8")
    code = (ROOT / "lean" / "PolygonSelection.lean").read_text(encoding="utf-8")
    tuples = re.findall(r"\\entry\{([0-6])([0-6])\}\{([0-3]{6})\}", tex)
    rows = sorted((int(x), int(y), tuple(map(int, m))) for x, y, m in tuples)
    other = sorted(tuple(map(int, item.split()))
                   for item in re.findall(r"^  row ((?:\d ){7}\d)", code, re.M))
    assert len(set(rows)) == len(rows) == 79
    assert other == [(x, y, *m) for x, y, m in rows]
    for _, _, (a, b, c, u, v, w) in rows:
        assert a <= 2 and b <= 2 and c <= 3 and 2 >= u >= v >= w
    return rows


# First check. Use just the compressed histories and numeric profiles, as in
# the recurrence in the paper. Each result table is a lower bound, so it
# suffices for the new profile to dominate one row with the same histories.
def advance(x, paid, outer):
    if x == 0:
        return None if paid else 0
    if x == 1:
        return None if paid and not outer else 1
    if x >= 5:
        return None if x == 6 and paid else x + int(paid)
    if paid:
        return None if x == 4 else x + 1
    return 2 if x == 2 else 4


def compatible(x, y):
    if min(x, y) < 2:
        return x == y
    if max(x, y) > 4:
        return min(x, y) >= 5 and x + y <= 11
    return min(x, y) == 2 or x == y == 3


def weak(x):
    return int(x == 1 or x >= 5)


def initial(x, y, owner):
    a = 2 - weak(x) if x else 0
    b = 2 - weak(y) if y else 0
    d = max(0, a + b - 2)
    return a, b, OFFER if owner == "-" else CLOSED, d, d, 0


def extend(left, right, z, owner):
    a, b, c, u, _, w = left
    d, f, g, i, _, k = right
    free = owner == "-"

    def join(s, t):
        return max(0, s + t + weak(z) - 2) if s and t else 0

    x = max(a if g else 0, join(u, d))
    y = max(f if c else 0, join(b, i))
    if join(b, d) or (c and g and OFFER in (c, g)):
        off = OFFER if free else CLOSED
    else:
        off = int(bool(c and g and free))
    settled = max(0, a + f - 2, join(u, k), join(w, i))
    any_rank = max(settled, join(u, i)) if free else settled
    return x, y, off, any_rank, settled, settled if free else 0


def certificate(rows):
    def check(x, y, m):
        assert any((x, y) == (i, j) and all(a >= b for a, b in zip(m, low))
                   for i, j, low in rows), (x, y, m)

    base = pairs = internal = final = 0
    for x, y, e in product((0, 1, 2, 5), (0, 1, 2, 5), OWNERS):
        left = advance(x, e == "X", True)
        right = advance(y, e == "Y", True)
        if None not in (left, right):
            check(left, right, initial(x, y, e))
            base += 1
    for (x, z, l), (q, y, r) in product(rows, repeat=2):
        if not compatible(z, q):
            continue
        pairs += 1
        for e in OWNERS:
            m = extend(l, r, z, e)
            for outer in (False, True):
                i = advance(x, e == "X", outer)
                j = advance(y, e == "Y", outer)
                if None in (i, j):
                    continue
                if outer:
                    a, b, c, _, v, _ = m
                    assert a or b or c >= CLOSED or (c and e == "-") or v
                    final += 1
                else:
                    check(i, j, m)
                    internal += 1
    assert (base, pairs, internal, final) == (40, 1214, 1988, 2278)
    print(f"certificate: {len(rows)} rows in TeX and Lean, {base} leaves, "
          f"{pairs} compatible pairs, {internal} internal and {final} final joins")


# Independent reconstruction. Keep the exact charge count and recency,
# the actual attainable costs, and each status, without dominance pruning.
def debit(history, owner, outer):
    kind, count, last = history
    if owner:
        if count == LIMIT[kind] or (kind == "A" and not outer):
            return None
        if kind == "R" and count and not last:
            return None
        count += 1
    return kind, count, owner


def close_at(left, right):
    s, i, a = left
    t, j, b = right
    return (s == t and i + j <= LIMIT[s] and
            (s != "R" or not i or not j or (a and b)))


def leaves():
    for s, t, e in product(TYPES, TYPES, OWNERS):
        l = debit((s, 0, False), e == "X", True)
        r = debit((t, 0, False), e == "Y", True)
        if not l or not r:
            continue
        rel = set()
        for a, b in product(range(1 + (s != "N")), range(1 + (t != "N"))):
            cost = PRICE[s] * a + PRICE[t] * b
            if cost <= 1:
                rank = OFFER if a == b == 0 and e == "-" else CLOSED
                rel.add((a, b, cost, rank))
        yield l, r, frozenset(rel)


@cache
def glue(left, right, kind, free):
    rel = set()
    for (a, k, u, r), (j, b, v, s) in product(left, right):
        if j != k:
            continue
        cost = u + v - k * PRICE[kind]
        assert cost >= 0
        if cost > 1:
            continue
        if not a and not b:
            cost = 0
        if a != b:
            rel.add((a, b, cost, CLOSED))
        elif k != a or OFFER in (r, s):
            rel.add((a, b, cost, OFFER if free else CLOSED))
        elif free:
            rel.add((a, b, cost, PENDING))
    return frozenset(rel)


def encode(h):
    s, count, last = h
    if s == "R":
        return 2 if not count else 3 if count == 1 and last else 4
    return 5 + count if s == "B" else int(s == "A")


def compress(state):
    l, r, rel = state
    m = [0] * 6
    for x, y, cost, rank in rel:
        if x != y:
            m[y] = max(m[y], 2 - cost)
        elif x:
            for i in range(3, 3 + rank):
                m[i] = max(m[i], 2 - cost)
        else:
            m[2] = max(m[2], rank)
    return encode(l), encode(r), tuple(m)


def independent(rows):
    states = delta = set(leaves())
    pairs = finals = 0
    while delta:
        results = set()
        for first, second in ((states, delta), (delta, states - delta)):
            for (x, z, left), (w, y, right) in product(first, second):
                if not close_at(z, w):
                    continue
                pairs += 1
                for e in OWNERS:
                    i, j = debit(x, e == "X", True), debit(y, e == "Y", True)
                    if i is None or j is None:
                        continue
                    rel = glue(left, right, z[0], e == "-")
                    finals += 1
                    assert any(rank != PENDING or (e == "-" and a == b == 0)
                               for a, b, cost, rank in rel)
                    i = debit(x, e == "X", False)
                    j = debit(y, e == "Y", False)
                    if i is not None and j is not None:
                        results.add((i, j, rel))
        delta = results - states
        states = states | delta

    profiles = set(map(compress, states))
    minimal = [(x, y, m) for x, y, m in profiles
               if not any((i, j) == (x, y) and p != m and
                          all(a <= b for a, b in zip(p, m))
                          for i, j, p in profiles)]
    assert len(states) == 931 and sorted(minimal) == rows
    print(f"full closure: {len(states)} signatures, {pairs} pairs, {finals} final "
          f"joins, {len(profiles)} profiles, {len(minimal)} minimal")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    proof = read_rows()
    certificate(proof)
    independent(proof)
