"""Verify the examples without importing the generating code.

All coordinates are integer homogeneous rows, all tests exact. Run with
assertions enabled from a checkout containing attachments and crossings.
"""

import json
import sys
from collections import defaultdict
from itertools import pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from attachments.check import Geometry
from crossings.solid import check_solid


def sides(ring):
    return list(pairwise(ring + ring[:1]))


def inspect(data):
    rows = data["points"]
    assert rows["p"] == [0, 0, 0, 1]
    assert all(a[2] > 0 for x, a in rows.items() if x != "p")
    g = Geometry(rows)
    rings = data["rings"]

    def area(a, b, c):
        return g.det(a, b, c, "p")

    def convex(r):
        assert len(r) >= 3 and len(set(r)) == len(r)
        for a, b in sides(r):
            assert all(area(a, b, v) > 0 for v in r if v not in (a, b))

    old = set(map(frozenset, data["old"]))
    assert len(old) == len(data["old"]) and all(len(t) == 4 for t in data["old"])
    hull = check_solid(rows, old)
    tri = {f for f in hull if len(f) == 3}
    boundary = set(rows) - set(rings) - {"p"}
    assert set().union(*rings.values()) == boundary
    assert len(rings) >= 2
    at = defaultdict(list)
    incident = {}
    fan = set()
    for x, r in rings.items():
        convex(r)
        for a, b in sides(r):
            assert area(a, b, x) > 0 and (a, b) not in incident
            assert g.support((a, b, x)) in hull
            at[frozenset((a, b))].append(x)
            incident[a, b] = x
            fan.add(frozenset(("p", x, a, b)))
    assert old == fan
    rim = {}
    neighbors = {x: set() for x in rings}
    for (a, b), x in incident.items():
        if (b, a) not in incident:
            assert frozenset(("p", a, b)) in tri and a not in rim
            rim[a] = b
        else:
            y = incident[b, a]
            neighbors[x].add(y)
    order = [min(boundary)]
    while len(order) < len(boundary):
        order.append(rim[order[-1]])
    assert set(order) == boundary == set(rim) and rim[order[-1]] == order[0]
    convex(order)
    seen = [next(iter(rings))]
    for x in seen:
        seen.extend(y for y in neighbors[x] if y not in seen)
    assert set(seen) == set(rings)
    seams = {e for e, v in at.items() if len(v) == 2}
    assert len(seams) == len(rings) - 1
    for x, r in rings.items():
        marks = [i for i, e in enumerate(sides(r)) if frozenset(e) in seams]
        assert len(marks) == len(neighbors[x])
        for i, j in pairwise(marks + [marks[0] + len(r)]):
            assert j - i - 1 >= 4
        for i in marks:
            for j in (i - 1, i, (i + 1) % len(r)):
                assert frozenset((x, *sides(r)[j])) in tri

    # Orient the determinant using [x b y]. In particular this test
    # does not use the interpolating planes in the generator.
    weights = {}
    for e in seams:
        a, b = sorted(e)
        x, y = at[e]
        assert {x, y} == {incident[a, b], incident[b, a]}
        see = set()
        cheap = False
        for s, t in ((a, b), (b, a)):
            for u, v in ((x, y), (y, x)):
                (z,) = [
                    r
                    for p, r in sides(rings[u]) + [(j, i) for i, j in sides(rings[u])]
                    if p == s and r != t
                ]
                orient = area(u, t, v)
                assert orient * area(s, z, u) > 0 and orient * area(s, u, t) > 0
                assert orient * area(s, t, v) > 0 and orient * area(s, z, v) > 0
                if orient * area(z, u, v) > 0:
                    see.add((s, u))
                    if orient * g.det(z, u, t, v) > 0:
                        cheap = True
        if not cheap:
            assert {(a, x), (b, y)} <= see or {(b, x), (a, y)} <= see
        weights[e] = 3 if cheap else 4
    assert len(weights) == len(data["seams"])
    assert weights == {frozenset((a, b)): c for a, b, c in data["seams"]}
    omit = frozenset(data["omit"])
    assert weights[omit] == max(weights.values())
    W = sum(weights.values())
    target = {"cycle": W, "path": W - weights[omit]}
    if data["layout"] == "chain":
        ws = data["widths"]
        k = len(ws)
        assert k == len(rings) and min(ws) >= 4
        flats = data["flat"]
        assert sorted(set(flats)) == flats and set(flats) <= set(range(k))
        expect = set()
        prev = None
        sides_out = []
        for i, h in enumerate(ws):
            x = f"x{i}"
            r = rings[x]
            assert len(r) == 2 * h + 2
            A, C = frozenset(r[:2]), frozenset(r[h + 1 : h + 3])
            if i:
                assert A == prev and A in seams
            else:
                assert A not in seams
                sides_out.append(A | {"p"})
            if i == k - 1:
                assert C not in seams
                sides_out.append(C | {"p"})
            prev = C
            assert all(
                frozenset(e) not in seams
                for j, e in enumerate(sides(r))
                if j not in (0, h + 1)
            )
            run = r[h + 1 :] + r[:1]
            convex([x] + run)
            assert all(frozenset((x, a, b)) in tri for a, b in pairwise(run))
            if i in flats:
                expect.add(frozenset((x, *r[2:5])))
        assert len(expect) == len(flats) and hull - tri == expect
        target["prescribed"] = sum(ws) + k
    else:
        assert data["layout"] == "tree" and hull == tri and "prescribed" not in data

    stats = {}
    for mode, value in target.items():
        cells = list(map(frozenset, data[mode]))
        assert all(len(t) == 4 for t in data[mode])
        # Includes distinctness, extrema, hull, pairwise compatibility
        # and exact volume, also on the nonsimplicial examples.
        assert check_solid(rows, cells) == hull
        assert sum(g.vol(t) for t in old) == sum(g.vol(t) for t in cells)
        diff = len(old - set(cells))
        assert diff == value
        assert all(len(t & v) == 3 for t, v in pairwise(cells))
        retained = {e for e in seams if any((e | {"p"}) <= t for t in cells)}
        if mode == "cycle":
            assert len(cells) >= 3 and len(cells[0] & cells[-1]) == 3 and not retained
        elif mode == "path":
            assert retained == {omit}
        else:
            assert (
                sides_out[0] <= cells[0]
                and sides_out[1] <= cells[-1]
                and retained == seams
            )
        stats[mode] = (len(cells), diff)
    g.circuit.cache_clear()
    return len(rows), len(hull - tri), len(old), stats


if __name__ == "__main__":
    base = Path(__file__).resolve().parent
    files = sorted(base.glob("*.json"))
    assert {p.stem for p in files} == {
        "three",
        "four",
        "mixed",
        "wide",
        "branch",
        "forks",
    }
    for f in files:
        print(f.stem, *inspect(json.loads(f.read_text())), flush=True)
