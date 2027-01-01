"""Exact hull, ten walks and three flips in the same mesh on 211 vertices."""

import argparse
import json
from collections import Counter
from hashlib import sha256
from itertools import combinations, pairwise
from pathlib import Path

from family import cyclic, sides
from lift import outer_triangle
from ports import (
    APEX,
    CHANGED,
    PENTAGONS,
    RIM,
    SINGLES,
    SQUARE,
    TWO,
    dual,
    profiles,
    template,
)

PATCH = "da2df777b7f791d22bf227e7044bf6594d7b1570e240d8558eb51b777fd8bd19"


def sorted_set(s):
    return tuple(sorted(s))


def tetra(*points):
    assert len(set(points)) == 4
    return sorted_set(points)


def det3(a, b, c, d):
    x, y, z = (j - i for i, j in zip(a, b))
    u, v, w = (j - i for i, j in zip(a, c))
    r, s, t = (j - i for i, j in zip(a, d))
    return x * (v * t - w * s) + y * (w * r - u * t) + z * (u * s - v * r)


def det(points, cell):
    return det3(*(points[j] for j in cell))


def supports(points, facets):
    for t in facets:
        k = [det3(*(points[i] for i in t[:3]), x) for x in points]
        assert {i for i, z in enumerate(k) if not z} == set(t)
        assert (min(k) == 0) != (max(k) == 0)
    assert {i for t in facets for i in t} == set(range(len(points)))


def assemble(data):
    faces = template(1)
    discs = {}
    top = [tuple(t) for i, t in enumerate(faces) if i not in PENTAGONS and i != 0]
    for j in PENTAGONS:
        ids = dict(zip(data["rim"], faces[j]))
        rest = [i for i in range(24) if i not in ids]
        ids.update((v, 21 + 19 * (j - 2) + i) for i, v in enumerate(rest))
        discs[j] = {
            i: tuple(ids[a] for a in t)
            for i, t in enumerate(data["faces"])
            if i not in data["removed"]
        }
        top.extend(discs[j].values())
    close = [(APEX, a, b) for a, b in cyclic(RIM)]
    hull = [SQUARE, faces[12], *top[3:], *close]
    assert len(hull) == 417 and len(top) == 413
    return discs, top, hull


def exchange(points, a, b):
    # Strict crossing of the shared face by the segment between opposite tips.
    e = sorted_set(set(a) & set(b))
    (u,) = set(a) - set(b)
    (v,) = set(b) - set(a)
    pairs = [(x, y) for x, y in cyclic(e)]
    vals = [det(points, (u, v, x, y)) for x, y in pairs]
    if min(vals) * max(vals) <= 0 or det(points, (*e, u)) * det(points, (*e, v)) >= 0:
        return None
    return [tetra(u, v, x, y) for x, y in pairs]


def cover(data, discs, points, old):
    local = {
        i: {j: tetra(APEX, *t) for j, t in row.items()} for i, row in discs.items()
    }
    mesh = set(old)
    switches = {}
    for i in sorted(CHANGED):
        for a, b in cyclic(data["fan"]):
            e = exchange(points, local[i][a], local[i][b])
            if e:
                switches[i] = (a, b, e)
                mesh.remove(local[i][a])
                mesh.remove(local[i][b])
                mesh.update(e)
                break
        assert i in switches
    assert len(mesh) == 416 and len(old - mesh) == 6
    return local, mesh, switches


def paths(data, faces, local, switch, i, word):
    def port(j):
        return (APEX, faces[i][j], faces[i][(j + 1) % len(faces[i])])

    def expand(ids, begin, end):
        seq = [local[i][m] for m in ids]
        if i in CHANGED:
            a, b, added = switch[i]
            (chosen,) = [j for j, w in enumerate(ids) if w in (a, b)] or [None]
            if chosen is not None:
                l = seq[chosen - 1] if chosen else port(begin)
                r = seq[chosen + 1] if chosen + 1 < len(seq) else port(end)
                (x,) = [c for c in added if len(set(c) & set(l)) == 3]
                (y,) = [c for c in added if len(set(c) & set(r)) == 3]
                (z,) = set(added) - {x, y}
                seq[chosen : chosen + 1] = [x, z, y]
        return seq

    out = {}
    if i not in PENTAGONS:
        a, b = map(int, word)
        out[a] = (b, [tetra(APEX, *faces[i])])
    else:
        key = "modified" if i in CHANGED else "ordinary"
        available = [row for row in data[key] if row["name"].replace("/", "") == word]
        if i in CHANGED:
            available = [q for q in available if q["omit"] in switch[i][:2]]
        cert = available[0]
        for j, part in enumerate(cert["paths"]):
            a, b = map(int, word[2 * j : 2 * j + 2])
            out[a] = b, expand(part, a, b)
    for a, (b, route) in list(out.items()):
        assert set(port(a)) <= set(route[0])
        assert set(port(b)) <= set(route[-1])
        out[b] = a, route[::-1]
    return out


def route(data, local, switch, row):
    f = template(1)
    n = dual(1)
    chunks = {i: paths(data, f, local, switch, i, row[i]) for i in range(1, 14)}
    a, b = map(int, row[0])
    last, cur = 0, n[0][a]
    seq = []
    while cur:
        j, step = chunks[cur][n[cur].index(last)]
        seq.extend(step)
        last, cur = cur, n[cur][j]
        assert len(seq) <= 416
    assert n[0].index(last) == b
    return seq


def verify(points, top, mesh, orders):
    old = {tetra(APEX, *t) for t in top}
    boundary = top + [(APEX, *e) for e in sides(RIM)]
    ref = {sorted_set(t) for t in boundary}
    volumes = set()
    for cells in (old, mesh):
        inc = Counter(t for c in cells for t in combinations(c, 3))
        assert {t for t, k in inc.items() if k == 1} == ref
        assert set(inc.values()) == {1, 2}
        vals = [abs(det(points, t)) for t in cells]
        assert min(vals) > 0
        volumes.add(sum(vals))
    assert len(volumes) == 1
    assert set(orders) == set(SINGLES)
    for key, cells in orders.items():
        assert set(cells) == mesh and len(cells) == len(mesh)
        for x, y in pairwise(cells):
            assert len(set(x) & set(y)) == 3
        for i, t in zip(map(int, key), (cells[0], cells[-1])):
            assert {APEX, *sides(RIM)[i]} <= set(t)


def main():
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled.")
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "disk",
        type=Path,
        nargs="?",
        default=Path(__file__).resolve().parents[1] / "pentagons/patch.json",
    )
    parser.add_argument("--write", type=Path)
    args = parser.parse_args()
    raw = args.disk.read_bytes()
    assert sha256(raw).hexdigest() == PATCH
    data = json.loads(raw)
    discs, top, hull = assemble(data)
    points = outer_triangle(hull[:-5] + hull[-4:], hull[-5])
    assert len(points) == 211
    supports(points, hull)
    print(
        "Hull",
        len(points),
        "sites,",
        len(hull),
        "facets",
        "maximum coordinate length",
        max(abs(v).bit_length() for p in points for v in p),
    )
    old = {tetra(APEX, *t) for t in top}
    local, mesh, switches = cover(data, discs, points, old)
    print("Flips", [(i, *row[:2]) for i, row in switches.items()])
    answers = profiles(1, CHANGED, SINGLES + TWO)
    orders = {s: route(data, local, switches, row) for s, row in answers.items()}
    verify(points, top, mesh, orders)
    obj = {
        "points": points,
        "cells": sorted(mesh),
        "orders": {
            s: [sorted(mesh).index(c) for c in row] for s, row in orders.items()
        },
    }
    out = (json.dumps(obj, sort_keys=True, separators=(",", ":")) + "\n").encode()
    print("Verified", len(orders), "orders on", len(mesh), "cells")
    print("Output SHA-256", sha256(out).hexdigest())
    if args.write:
        args.write.write_bytes(out)


if __name__ == "__main__":
    main()
