"""A rational strictly blocked realization and all three marked orders for k=1."""

import itertools
import json
from argparse import ArgumentParser
from fractions import Fraction
from hashlib import sha256
from math import gcd
from pathlib import Path

from check import WORDS
from family import Family, edges, neighbors
from lift import average, det2, integral, lift
from solid import supports


def position(f, b):
    keep = set(f.branch + [0])
    outer = [t for j, t in enumerate(f.faces) if j not in keep]
    fixed = {0: (0, 0), 1: (1, 0), 2: (0, 1)}
    tips = {0: 2, 2: 0}
    age = {0: 0, 1: 0, 2: 0}
    for j in f.branch:
        x, y, z = f.faces[j]
        tips[z] = tips[x]
        fixed[z] = tuple(Fraction(a + c, 2) for a, c in zip(fixed[x], fixed[y]))
        age[z] = max(age[x], age[y]) + 1
    q = average(neighbors(outer), fixed)
    pts = integral([q[v] for v in range(f.n)])
    h = lift(outer, pts)
    d = pts[1][0]
    heights = [
        d * (h[i] - h[0]) - x * (h[1] - h[0]) - y * (h[2] - h[0])
        for i, (x, y) in enumerate(pts)
    ]
    den = gcd(*heights)
    heights = [z // den for z in heights]
    assert heights[:3] == [0, 0, 0] and min(heights[3:]) > 0
    depth = max(age.values())
    for i, depth_i in age.items():
        if depth_i:
            delta = Fraction(1, 1 << (b * (depth + 1 - depth_i)))
            q[i] = tuple((1 - delta) * s + delta * t for s, t in zip(q[i], q[tips[i]]))
    pts = integral([q[v] for v in range(f.n)])
    hull = [(*p, heights[i]) for i, p in enumerate(pts)]
    supports(hull, f.faces)
    inc = edges(f.faces)
    for j in f.branch:
        x, y, z = f.faces[j]
        for a, c in ((x, y), (y, x)):
            (k,) = [v for v in inc[tuple(sorted((z, a)))] if v != j]
            (w,) = set(f.faces[k]) - {a, z}
            # z lies strictly between a and the open opposite segment.
            tri = [a, c, w]
            assert all(
                det2(pts[s], pts[t], pts[z]) * det2(pts[s], pts[t], pts[r]) > 0
                for s, t, r in [tri, tri[1:] + tri[:1], tri[2:] + tri[:2]]
            )
    m = max(heights) + 1
    hom = [[m * x, m * y, m * z, m - z] for x, y, z in hull]
    return hom + [[0, 0, -m, 1]]


def order(f, mark):
    colors = {}
    for region, word in zip(f.pieces, (WORDS[mark], WORDS[4], WORDS[5])):
        row = {v: int(c) for v, c in zip(sorted(neighbors(region)), word, strict=True)}
        change = {row[v] ^ colors[v] for v in colors.keys() & row.keys()}
        assert len(change) <= 1
        shift = next(iter(change), 0)
        colors.update({v: b ^ shift for v, b in row.items()})
    adj = [[] for _ in f.faces]
    for (a, b), (u, v) in edges(f.faces).items():
        if colors[a] != colors[b]:
            adj[u].append(v)
            adj[v].append(u)
    assert all(len(t) == 2 for t in adj)
    prev, v = 0, adj[0][0]
    seq = []
    while v:
        assert v not in seq
        seq.append(v)
        a, b = adj[v]
        prev, v = v, a if a != prev else b
    assert sorted(seq) == list(range(1, len(f.faces)))
    cells = [sorted([*f.faces[j], f.n]) for j in seq]
    assert all(len(set(a) & set(b)) == 3 for a, b in itertools.pairwise(cells))
    assert set(cells[0]) & set(cells[-1]) & {0, 1, 2} == {mark}
    return seq


def main():
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled.")
    parser = ArgumentParser()
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    f = Family(1)
    hom = position(f, 72)
    orders = [order(f, m) for m in range(3)]
    obj = {"homogeneous": hom, "faces": f.faces, "orders": orders}
    out = (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()
    print(
        "Sites including stack",
        len(hom),
        "cells",
        len(orders[0]),
        "branch triangles",
        len(f.branch),
        "output SHA-256",
        sha256(out).hexdigest(),
    )
    if args.write:
        args.write.write_bytes(out)


if __name__ == "__main__":
    main()
