"""Replay integer certificates, rational coordinate formulas and the seed obstruction."""

import json
import sys
from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, pairwise
from pathlib import Path
from subprocess import check_output

from intersections import check_pairs

HERE = Path(__file__).resolve().parent
SEED = json.loads((HERE / "seed84.json").read_text())

LARGE = {
    "hard-triangle-cycle": (737, 3242, True),
    "hard-quadrangle-cycle": (733, 3248, True),
    "hard-local": (247, 1812, False),
    "hard-local-cycle": (248, 1974, True),
}
SMALL = {
    "one-edge": (13, 10, False),
    "one-edge-cycle": (13, 19, True),
    "minimum-cycle": (11, 15, True),
    "skew-left-cycle": (13, 20, True),
    "skew-right-cycle": (13, 20, True),
    "delayed-cycle": (13, 20, True),
    "chain": (49, 90, False),
    "chain-cycle": (49, 91, True),
    "chain-skew-left-cycle": (49, 93, True),
    "chain-flip-left-cycle": (49, 94, True),
    "chain-flip-right-cycle": (49, 94, True),
    "chain-polygon-cycle": (50, 97, True),
    "diagonal": (13, 10, False),
    "diagonal-chain": (49, 90, False),
    "diagonal-other-cycle": (13, 18, True),
    "polygon-cycle": (26, 51, True),
    "single-triangle-cycle": (5, 3, True),
}
CASES = LARGE | SMALL


def check(ok, why):
    if not ok:
        raise ValueError(why)


def face_plane(V, f):
    p, q, r = (V[i] for i in f)
    x, y, z = (q[k] - p[k] for k in range(3))
    s, t, u = (r[k] - p[k] for k in range(3))
    a, b, c = y * u - z * t, z * s - x * u, x * t - y * s
    d = a * p[0] + b * p[1] + c * p[2]
    return lambda v: a * v[0] + b * v[1] + c * v[2] - d


def hull(V, raw, quad=False):
    check(all(len(p) == 3 and all(type(x) is int for x in p) for p in V), "coordinates")
    check(len(set(map(tuple, V))) == len(V), "repeated point")
    F = {tuple(sorted(f)) for f in raw}
    check(len(F) == len(raw) == 2 * len(V) - 4, "facet count")
    check(set().union(*F) == set(range(len(V))), "missing vertex")
    volume = 0
    strict = set()
    polygons = defaultdict(list)
    for f in F:
        check(len(f) == len(set(f)) == 3, "bad facet")
        side = face_plane(V, f)
        values = [side(p) for p in V]
        signs = {v > 0 for v in values if v}
        check(len(signs) == 1, "non-supporting facet")
        on_plane = frozenset(i for i, v in enumerate(values) if not v)
        if len(on_plane) == 3:
            strict.update(f)
        else:
            polygons[on_plane].append(set(f))
        volume += abs(values[0])
    check(len(strict) == len(V), "vertex without strict support")
    check(len(polygons) == int(quad), "unexpected polygon count")
    for polygon, triangles in polygons.items():
        check(len(polygon) == 4 and len(triangles) == 2, "bad polygon subdivision")
        x, y = triangles
        check(len(x & y) == 2 and x | y == polygon, "bad diagonal")
        a, b = x & y
        c, d = x ^ y
        apex = next(i for i in range(len(V)) if i not in polygon)
        test = face_plane(V, (a, b, apex))
        check(test(V[c]) * test(V[d]) < 0, "overlapping boundary triangles")
    return F, volume


def coordinates(name, V):
    """Evaluate the four coordinate formulas using unscaled rationals."""
    source = SEED["vertices"]
    scale, rem = divmod(V[1][0], source[1][0])
    check(not rem and scale > 0, "scale")
    check(V[:84] == [[x * scale for x in p] for p in source], "moved seed")
    a, b, c = SEED["facets"][0]
    check((a, b, c) == (0, 1, 5), "chosen facet")
    d = next(
        v
        for f in SEED["facets"]
        if a in f and b in f and c not in f
        for v in f
        if v not in (a, b)
    )
    local = name.startswith("hard-local")
    n = len(V) - 84
    t = len(SEED["facets"]) - (2 if "quadrangle" in name else 1)
    count = t if local else 4 * t + 1
    check(n == count + (name == "hard-local-cycle"), "strip length")
    H, eta, G, J = 2**170, Q(1, 2**400), 2**200, 2**160
    for axis in range(3):
        A, B, C, D, W = (source[v][axis] for v in (a, b, c, d, 2))
        q = Q(13 * A + 31 * B, 44)
        p = A + Q(B + C - 2 * A, H) + Q(A - W, H**2)
        for i in range(1, count + 1):
            s = Q(i, count + 1)
            if local:
                coord = p + i * eta * (C - q) + (i * eta) ** 2 * (q - p)
            elif "quadrangle" in name:
                coord = (
                    q
                    + (
                        (1 - s) * (q - C)
                        + s * (q - D)
                        + s * (1 - s) * (2 * q - C - D) / (2 * J)
                    )
                    / G
                )
            else:
                coord = (1 - s) * q + s * C + s * (1 - s) * (q - W) / G
            check(V[83 + i][axis] == coord * scale, "strip coordinate")
        if name == "hard-local-cycle":
            z = (A + p + (t - 1) * eta * (C - q)) / 2
            check(V[-1][axis] == z * scale, "closing vertex")
    if local:
        check(max(abs(x) for p in V[84:] for x in p) * (1 << 120) < scale, "neighborhood")


def row_counts(name, cells):
    """Recover rows from the mesh, independently of the construction log."""
    rows = defaultdict(set)
    for cell in cells:
        old = frozenset(i for i in cell if i < 84)
        if len(old) == 2:
            rows[tuple(sorted(cell - old))].add(old)
    fronts = [rows[e] for e in sorted(rows)]
    longest = max(map(len, fronts))
    repeats = sum(left == right and len(left) > 2 for left, right in pairwise(fronts))
    expected = {
        "hard-triangle-cycle": (18, 43),
        "hard-quadrangle-cycle": (18, 44),
        "hard-local": (19, 0),
        "hard-local-cycle": (19, 0),
    }
    check((longest, repeats) == expected[name], "row statistics")
    return longest, repeats


def seed_test():
    V, F = SEED["vertices"], SEED["facets"]
    check(V[0] == [0, 0, 0] and len(V) == 84 and len(F) == 164, "seed data")
    check(max(abs(x) for p in V for x in p) < 2**34, "seed coordinate bound")
    hull(V, F)
    for f in combinations(range(1, 84), 3):
        check(face_plane(V, f)(V[0]) != 0, "coplanarity on vertex zero")
    seen = set()
    summaries = []
    for start in range(4, 164, 41):
        block = [set(f) for f in F[start : start + 37]]
        touched = set().union(*block)
        check(not seen & touched, "overlapping blocks")
        seen.update(touched)
        adj = [set() for i in range(38)]
        for i, f in enumerate(block, 1):
            for j, g in enumerate(block, 1):
                if len(f & g) == 2:
                    adj[i].add(j)
            if len(adj[i]) == 2:
                adj[i].add(0)
                adj[0].add(i)
        check(all(len(n) == 3 for n in adj), "not cubic")
        calls = 0

        def search(v, unseen, adj=adj):
            nonlocal calls
            calls += 1
            if not unseen:
                return 0 in adj[v]
            allowed = unseen | {v, 0}
            if any(len(adj[t] & allowed) < 2 for t in unseen):
                return False
            return any(search(w, unseen - {w}) for w in sorted(adj[v] & unseen))

        check(not search(0, set(range(1, 38))), "completed block has a cycle")
        summaries.append(calls)
    print("Seed. Four non-Hamiltonian completions, search sizes", summaries, flush=True)


def verify(name, doc):
    n, size, cyclic = CASES[name]
    V = doc["vertices"]
    C = list(map(frozenset, doc["cells_in_path_order"]))
    check(len(V) == n and len(C) == size and doc["cycle"] == cyclic, "wrong instance")
    check(
        len(set(C)) == size and set().union(*C) == set(range(n)),
        "duplicate or missing vertex",
    )
    check(all(len(t) == 4 for t in C), "invalid tetrahedron")
    for x, y in zip(C, C[1:] + (C[:1] if cyclic else [])):
        check(len(x & y) == 3, "broken dual contact")
    quad = "polygon" in name or name.startswith("diagonal")
    F, hull_volume = hull(V, doc["facets"], quad)
    incident = defaultdict(list)
    volume = 0
    for t in C:
        for v in t:
            f = tuple(sorted(t - {v}))
            h = face_plane(V, f)(V[v])
            check(h != 0, "flat tetrahedron")
            incident[f].append(h > 0)
        volume += abs(h)
    check(hull_volume == volume, "volume mismatch")
    check(F == {f for f, q in incident.items() if len(q) == 1}, "wrong boundary")
    check(
        all(f in F or sorted(q) == [False, True] for f, q in incident.items()),
        "nonmatching faces",
    )
    if name in SMALL:
        pairs = check_pairs(V, doc["cells_in_path_order"])
        check(pairs == size * (size - 1) // 2, "pair count")
        detail = f"{pairs} pairs"
    else:
        coordinates(name, V)
        longest, repeats = row_counts(name, C)
        detail = f"maximum row {longest}, {repeats} repetitions"
    if name.startswith("hard-local"):
        img = [frozenset(v if v < 84 else 0 for v in t) for t in C]
        img = [t for t in img if len(t) == 4]
        pull = {frozenset([0] + f) for f in SEED["facets"] if 0 not in f}
        check(len(img) == len(pull) == 153 and set(img) == pull, "wrong collapse")
        if not cyclic:
            check(
                sum(len(x & y) != 3 for x, y in pairwise(img)) == 57,
                "inherited contacts",
            )
    print(
        name,
        n,
        "vertices,",
        size,
        "cells,",
        len(incident) - len(F),
        "interior triangles,",
        detail,
        flush=True,
    )


def negative_control(name, doc):
    row = doc["cells_in_path_order"]
    first = set(row[0])
    try:
        # A permutation leaves the cells unchanged but breaks the traversal.
        j = next(j for j in range(2, len(row)) if len(first & set(row[j])) != 3)
    except StopIteration:
        # All vertices of the three-cell cycle are adjacent.
        check(len(row) == 3, "unexpected complete dual")
        row[1] = row[0]
        expected = "duplicate or missing vertex"
    else:
        row[1], row[j] = row[j], row[1]
        expected = "broken dual contact"
    try:
        verify(name, doc)
    except ValueError as failure:
        if str(failure) != expected:
            raise
    else:
        raise ValueError("invalid control accepted")


if __name__ == "__main__":
    names = sys.argv[1:] or list(CASES)
    if names == ["--small"]:
        names = list(SMALL)
    if any(name not in CASES for name in names):
        raise SystemExit("Choose --small or one or more names from " + ", ".join(CASES))
    if any(name in LARGE for name in names):
        seed_test()
    for name in names:
        doc = json.loads(check_output(["node", str(HERE / "strip.mjs"), "--emit", name]))
        verify(name, doc)
        negative_control(name, doc)
    print("All", len(names), "negative controls rejected.")
