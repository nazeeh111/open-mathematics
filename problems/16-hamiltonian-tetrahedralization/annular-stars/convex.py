"""Direct test of the interval construction, including a flat end spoke."""
from collections import Counter
from fractions import Fraction as Rat
from itertools import combinations
import argparse
import json

from check import audit, dot, plane
from geometry import adjacency, edge, homogeneous, sphere, tri
from reproduce import contour, free, prism, rim_order

if not __debug__:
    raise SystemExit("Run without Python optimization")


def fixture(peel):
    # Rim 0,1,2,3,4,5,6,7. The opening is 0,3,5. The gap at 1
    # and at 7 is zero. The red interval is 0,1 and its next site is 2.
    F = (0, 3, 5)
    X = {F, (0, 1, 3), (1, 2, 3), (3, 4, 5), (0, 5, 7), (5, 6, 7)}
    if peel:
        X.difference_update({(0, 1, 3), (1, 2, 3)})
        X.update({(0, 1, 2), (0, 2, 3)})
    widths = [1, 0, 1, 1, 2, 1, 1, 0]
    # The middle member at 4 is the fan center.
    T = sphere((X, F, widths, 11, False))
    t = T["lists"][4]
    assert t == [10, 11, 12]
    # Raise the center to the first of the planes on the neighboring
    # outer triangles. One end of this two-triangle run is then flat.
    q = T["q"]
    r = [Rat(a, q[11][-1]) for a in q[11][:-1]]
    levels = []
    for f in [(3, 4, 10), (4, 5, 12)]:
        a, b, c, d = plane(*(q[i] for i in f))
        height = -(a*r[0]+b*r[1]+d)/c
        levels.append((height, sorted((*f, 11))))
    height = min(h for h, _ in levels)
    assert height > r[2]
    q[11] = homogeneous([*r[:2], height])
    a, b, c, d = q[11]
    T["points"][11] = (2*a, 2*b, 2*c, 2*d-c)
    T["planes"] = [f for h, f in levels if h == height]
    return T


def add_at(path, p, side, top):
    """Absorb the tetrahedron with vertices p, side and top."""
    a, b = side
    j, = [i for i, t in enumerate(path) if {p, a, b} <= t]
    old = path[j]
    x, = old-{p, a, b}
    others = [frozenset((p, x, top, a)), frozenset((a, b, x, top)),
              frozenset((p, x, top, b))]
    assert 0 < j < len(path)-1
    prev, nxt = path[j-1] & old, path[j+1] & old
    first, = [f for f in others if prev <= f]
    last, = [f for f in others if nxt <= f]
    middle, = set(others)-{first, last}
    path[j:j+1] = [first, middle, last]


def build(peel):
    T = fixture(peel)
    original = T["T"].copy()
    if peel:
        T["T"] = {t for t in original if 1 not in t} | {(0, 2, 8)}
        T["adj"] = adjacency(T["T"])
    p = len(T["points"])-1
    c = {i: int(i in {2, 3, 5, 7, 8}) for i in range(p)}
    order = contour(T, c)
    final = set(T["T"])
    missing = final - set(order) - {T["F"]}
    edits = {}
    stats = Counter()

    for u in [4, 6]:
        L = T["lists"][u]
        assert not any(c[x] for x in L)
        star = [i for i, f in enumerate(order) if u in f]
        a, b = star[0], star[-1]
        assert star == list(range(a, b+1))
        assert a > 0 and b < len(order)-1
        start = tuple(sorted(set(order[a-1]) & set(order[a])))
        end = tuple(sorted(set(order[b]) & set(order[b+1])))
        if len(L) == 2:
            skipped = tri(u, *L)
            j = next(i for i in (a, b) if len(set(skipped) & set(order[i])) == 2
                     and free(T, skipped, order[i]))
            s = tuple(sorted(set(skipped) & set(order[j])))
            z, = set(skipped)-set(s)
            part = [frozenset((*t, p)) for t in order[j-1:j+2]]
            add_at(part, p, s, z)
            edits[j] = (j, part[1:-1])
            stats["direct"] += 1
            continue

        ring = rim_order(T, u)
        extra = {}
        if L[0] not in start:
            L = L[::-1]
        for k, old, tip, other in [(0, start, L[0], L[1]), (1, end, L[-1], L[-2])]:
            assert tip in old
            v, = set(old)-{tip}
            if sorted((u, v, tip, other)) not in T["planes"]:
                continue
            final.remove(tri(u, tip, v))
            final.remove(tri(u, tip, other))
            final.update([tri(u, v, other), tri(v, tip, other)])
            ring.remove(tip)
            extra[k] = (edge(v, other), frozenset((p, v, other, tip)))
            stats["flat"] += 1
        assert extra
        head, tail = [], []
        if 0 in extra:
            start, cell = extra[0]
            head.append(cell)
        if 1 in extra:
            end, cell = extra[1]
            tail.append(cell)
        chain = head + prism(T, u, start, end, "outer", ring) + tail
        edits[a] = (b, chain)

    path = []
    j = 0
    while j < len(order):
        if j in edits:
            j, sequence = edits[j]
            path.extend(sequence)
        else:
            path.append(frozenset((p, *order[j])))
        j += 1
    remaining = T["E"] & missing
    covered = T["E"]-remaining
    A = adjacency(T["E"])
    while remaining:
        side, pair = next((s, pair) for s, pair in sorted(A.items())
                          if set(pair) & remaining and set(pair) & covered)
        f, = remaining & set(pair)
        top, = set(f)-set(side)
        add_at(path, p, side, top)
        remaining.remove(f)
        covered.add(f)
        stats["added"] += 1
    if peel:
        host = frozenset((p, 0, 2, 8))
        i = path.index(host)
        assert 0 < i < len(path)-1
        cells = {frozenset((p, 1, *e)) for e in combinations((0, 2, 8), 2)}
        first, = (t for t in cells if host & path[i-1] <= t)
        last, = (t for t in cells if host & path[i+1] <= t)
        middle, = cells - {first, last}
        path[i:i+1] = [first, middle, last]
        final.remove((0, 2, 8))
        final.update(t for t in original if 1 in t)
        stats["restored"] += 1
    marks = [sorted((set(t) & set(T["F"])) | {p}) for t in [order[0], order[-1]]]
    cert = dict(points=T["points"], opening=T["F"], marks=marks, facets=T["planes"],
                sphere=sorted(original), final=sorted(final), path=list(map(sorted, path)))
    return cert, stats, len(missing)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", type=argparse.FileType("x"))
    parser.add_argument("--peel", action="store_true", help="also delete and restore a trivalent site")
    args = parser.parse_args()
    cert, stats, missed = build(args.peel)
    assert stats["flat"] and stats["added"] and stats["direct"]
    loss = audit(cert, full=True)
    if args.write:
        json.dump(cert, args.write, separators=(",", ":"))
        args.write.write("\n")
    print("Flat interval", len(cert["points"]), "vertices,", len(cert["path"]),
          "cells,", loss, "lost,", missed, "missed,", dict(stats))
