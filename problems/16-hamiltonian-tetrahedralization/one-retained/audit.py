"""Separate verification using two-colorings and contractions of paths.

This never calls the matching and route generator in routes.py. The prefix
test relaxes every marked interval to all matchings, including crossings.
"""

import re
from collections import defaultdict
from functools import cache
from pathlib import Path


def edge(a, b):
    return tuple(sorted((a, b)))


def sides(t):
    return [edge(a, b) for a, b in zip(t, t[1:] + t[:1])]


def words(labels):
    """All partial matchings, with arbitrary crossings."""
    if not labels:
        yield ""
        return
    yield from words(labels[1:])
    for i in range(1, len(labels)):
        for rest in words(labels[1:i] + labels[i + 1 :]):
            yield labels[0] + labels[i] + rest


def pairs(w):
    return zip(w[::2], w[1::2])


def trace(records, outside):
    adj = defaultdict(list)
    for u, v in records:
        adj[u].append(v)
        adj[v].append(u)
    if any(len(ns) != (1 if u in outside else 2) for u, ns in adj.items()):
        return None
    bits = ""
    for i, t in enumerate(outside):
        if t not in adj:
            continue
        (u,) = adj.pop(t)
        while u not in outside:
            a, b = adj.pop(u)
            u, t = (b if a == t else a), u
        adj.pop(u)
        bits += str(i) + str(outside.index(u))
    return None if adj else bits


def table(faces, exterior, hole=None, omit=None):
    """In a triangle use the two sides whose endpoint colors differ."""
    verts = sorted(set().union(*faces, *exterior))
    mask = {v: 1 << i for i, v in enumerate(verts)}
    sectors = [sides(f) for f in faces]
    flags = {e: mask[e[0]] + mask[e[1]] for tri in sectors for e in tri}
    if hole is not None:
        flags.update({e: mask[e[0]] + mask[e[1]] for e in hole})
    allbits = [sum(mask[i] for i in t) for t in faces]
    by_marks = defaultdict(list)
    if hole is not None:
        for request in child:
            by_marks[tuple(sorted(map(int, request)))].append(request)
    outputs = set()
    for paint in range(0, 1 << len(verts), 2):
        if any(((paint & a) in (0, a)) != (i == omit) for i, a in enumerate(allbits)):
            continue
        active = {e for e, b in flags.items() if (paint & b) not in (0, b)}
        parts = [
            tuple(e for e in tri if e in active)
            for i, tri in enumerate(sectors)
            if i != omit
        ]
        extra = [[]]
        if hole is not None:
            used = tuple(i for i, e in enumerate(hole) if e in active)
            extra = [
                [(hole[int(a)], hole[int(b)]) for a, b in pairs(r)]
                for r in by_marks[used]
            ]
        for step in extra:
            out = trace(parts + step, exterior)
            if out:
                outputs.add(out)
    return outputs


def layer(i):
    return [
        (0, i, i + 1),
        (i, i + 1, 20 + i + 1),
        (i, 20 + i, 20 + i + 1),
        (1, 20 + i, 20 + i + 1),
    ]


def local():
    # Give the two rings disjoint ranges. Distinguish them from 0 and 1.
    p, b = 0, 1
    faces = [t for i in range(2, 10) for t in layer(i)]
    faces = [tuple({10: 2, 30: 22}.get(j, j) for j in t) for t in faces]
    faces = [t for t in faces if 22 not in t]
    assert len(faces) == 27
    rim = sides((1, 23, 2, 9, 29))
    assert table(faces, rim) == child
    assert all("02" in table(faces, rim, omit=i) for i in (2, 3, 7))
    outside = lambda j: (
        sides((0, 3, 23, 1))[:3] + [edge(0, j), edge(j, 20 + j), edge(1, 20 + j)]
    )
    cavity = sides((3, 24, 25, 5, p))
    patch = [(3, 23, 24), (b, 23, 24), (b, 24, 25)]
    x = table(layer(3), outside(4))
    h = table(patch, outside(5), cavity)
    a = table(patch + layer(5) + layer(6), outside(7), cavity)
    b = table(patch + layer(5), outside(6), cavity)
    assert list(map(len, (x, h, a, b))) == [13, 19, 26, 21]
    print("Coloring calculation", len(child), len(x), len(h), len(a), len(b))
    return a, b


def lean_check(a, b):
    def even(t):
        return {w for w in t if sum(i in "012" for i in w) % 2 == 0}

    text = Path(__file__).with_name("RankCost.lean").read_text()
    for name, expected in (("regular", a), ("last", b)):
        body = text.split("def " + name + " : List Row :=", 1)[1].split("\n\n", 1)[0]
        rows = re.findall(r"\[([0-9,()]+)\]", body)
        actual = {"".join(c for c in s if c.isdigit()) for s in rows}
        assert len(rows) == len(actual) and actual == even(expected)
    print("Both Lean input lists agree.")


@cache
def attach(w, z):
    r = [(int(i), int(j)) for i, j in pairs(w)]
    s = [(int(i) + 3, int(j) + 3) for i, j in pairs(z)]
    return trace(r + s, [0, 1, 2, 6, 7, 8])


def relaxed(a, b):
    """Allow any nonempty routing on a marked interval, at cost width + 2."""
    allrows = list(words("012345"))
    assert len(allrows) == 76
    scores = [{"1425": 0}]  # the two wires from left ports 1 and 2

    def step(target):
        n = len(scores)
        candidates = {}
        # Try a clean last piece, or relax a suffix of any positive length.
        for i, group in enumerate(scores):
            for w, old in group.items():
                for z in allrows[1:]:
                    entry = attach(w, z)
                    if entry is None:
                        continue
                    cost = 0 if i == n - 1 and z in target else n - i + 2
                    candidates[entry] = min(candidates.get(entry, 10**5), old + cost)
        return candidates

    for n in range(1, 42):
        candidates = step(b)
        value = min(candidates[w] for w in ("1235", "1523") if w in candidates)
        assert value >= n - 1
        if n % 3 == 1:
            assert value == n - 1
        scores.append(step(a))
    print("Relaxed strip bounds through length 41 verified.")


child = {"01", "12", "23", "34", "04", "0123", "0134", "0412", "0423", "1234"}
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    regular, terminal = local()
    lean_check(regular, terminal)
    relaxed(regular, terminal)
