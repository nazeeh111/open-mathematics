"""Exact examples and combinatorial cross-checks for the cycle-cover paper."""

import json
from fractions import Fraction
from itertools import combinations, pairwise, product
from pathlib import Path

from construct import Geometry, construct, exceptional, read_points
from verify import check

HERE = Path(__file__).parent


def load(name):
    return json.loads((HERE / (name + ".json")).read_text())


def build(data, seed=0):
    w, m, events = construct(
        read_points(data["vertices"]),
        [frozenset(f) for f in data.get("marks", [])],
        apex=data.get("apex"),
        seed=seed,
    )
    raw = {
        "cells": sorted(map(sorted, w)),
        "selected": sorted(map(sorted, m)),
        "events": events,
    }
    stats = check(data, raw)
    return raw, stats


def negative():
    """Independent necessary condition on all meshes with one common apex."""
    data = load("square")
    P = read_points(data["vertices"])
    G = Geometry(P)
    V = set(range(len(P)))
    F, _ = G.facets(V)
    assert {frozenset(f) for f in F} == {
        frozenset(map(int, f))
        for f in [
            "0126",
            "014",
            "023",
            "034",
            "145",
            "156",
            "237",
            "267",
            "348",
            "378",
            "458",
            "567",
            "578",
        ]
    }
    tested = 0
    for p in sorted(V):
        black = {x for f in F if p in f for x in f}
        W = sorted(V - black)
        for bits in product((0, 1), repeat=len(W)):
            blue = {v for v, b in zip(W, bits) if b}
            assert any(p not in f and (set(f) <= blue or not set(f) & blue) for f in F)
            tested += 1
    raw, stats = build(data)
    assert raw == load("cycle")
    assert stats["volume6"] == "96" and stats["cycles"] == [10]
    scaled = [tuple(Fraction(y, 100) for y in x) for x in data["vertices"]]
    w, m, _ = construct(scaled, apex=3)
    assert sorted(map(sorted, w)) == raw["cells"]
    assert sorted(map(sorted, m)) == raw["selected"]
    other, info = build({**data, "apex": 0})
    assert sorted(info["cycles"]) == [4, 8] and "attach2" in other["events"]
    print("square: no mixed extension in", tested, "rim-fixed colorings over nine apices")
    print("square: one cycle", ["".join(map(str, t)) for t in stats["order"]])
    # Corrupt an internal selection. A certificate must not pass on volume alone.
    try:
        check(data, {**raw, "selected": raw["selected"][1:]})
    except AssertionError:
        pass
    else:
        raise AssertionError("corrupt face list accepted")


def marked():
    for name, seed, event in (("one", 6, "repair1"), ("joint", 2, "repair2")):
        raw, R = build(load(name), seed)
        assert event in raw["events"] and R["paths"] == [R["cells"]]
        print(name, event, R)
    O = [[0, 0, 1], [-1, 0, 0], [0, 1, 0], [1, 0, 0], [0, -1, 0], [0, 0, -1]]
    d = {"vertices": O, "marks": [[3, 4, 5], [0, 2, 3]], "apex": 3}
    raw, R = build(d)
    assert "repair3" in raw["events"] and R["paths"] == [4]
    print("octahedron", raw["events"], R)


def two_polygons():
    # Test the geometric switch separately from the choice of permissions.
    # p,x,a,b,c,d,u,v = 0,1,2,3,4,5,6,7. A=xaub, C=xcvd.
    d = load("quadrilaterals")
    g = Geometry(read_points(d["vertices"]))
    V = set(range(14))
    F, N = g.facets(V)
    assert min(map(len, N.values())) == 4 and exceptional(g, F, N, V, 0) == [1]
    assert {frozenset(f) for f in F if 1 in f} == {
        frozenset(r) for r in ((1, 2, 6, 3), (1, 3, 4), (1, 4, 7, 5), (1, 5, 2))
    }
    assert g.det(0, 1, 2, 4) == g.det(0, 1, 3, 5) == 0
    exterior = sorted(sorted([0, *f]) for f in F if 0 not in f and 1 not in f)
    local = [
        [0, 4, 6, 3],
        [0, 4, 2, 6],
        [4, 2, 6, 3],
        [4, 1, 2, 3],
        [2, 1, 4, 5],
        [2, 4, 7, 5],
        [0, 2, 4, 7],
        [0, 2, 7, 5],
    ]
    T = (
        [exterior[i] for i in [2, 1, 10, 4, 5, 3]]
        + local
        + [exterior[i] for i in [0, 9, 8, 11, 6, 7]]
    )
    M = [sorted(set(u) & set(v)) for u, v in pairwise(T)]
    assert M[5] == [0, 3, 4] and M[9] == [1, 2, 4] and M[13] == [0, 2, 5]
    out = check(d, {"cells": T, "selected": M + d["marks"]})
    assert out["paths"] == [20]
    print("quadrilateral switch: path", out["paths"], "volume times six", out["volume6"])


def sweep():
    # Cover every even marking at the admissible poles of the three small examples.
    count = 0
    for name in ["one", "joint", "square"]:
        points = load(name)["vertices"]
        g = Geometry(read_points(points))
        V = set(range(len(points)))
        F, N = g.facets(V)
        assert min(map(len, N.values())) >= 4
        for p in sorted(V):
            if len(exceptional(g, F, N, V, p)) > 1:
                continue
            L = [f for f in F if p in f and len(f) == 3]
            for k in range(0, len(L) + 1, 2):
                for marks in combinations(L, k):
                    build({"vertices": points, "marks": marks, "apex": p})
                    count += 1
    print("even markings", count)

    V = list(product((0, 1), repeat=3))
    for P in [
        V,
        V[:4] + [V[4]],
        V[:-1],
        [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)],
        [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 1)],
        [(x, y, z) for x, y in ((0, 0), (1, 0), (0, 1)) for z in (0, 1)],
    ]:
        _, st = build({"vertices": P})
        print("small", st["n"], st["paths"], st["cycles"])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    negative()
    marked()
    two_polygons()
    sweep()
