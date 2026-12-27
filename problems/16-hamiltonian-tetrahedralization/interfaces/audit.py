"""Replay full ordered meshes without using the generator or its drawings."""
from collections import defaultdict
from itertools import combinations, pairwise
from copy import deepcopy
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from crossings.solid import Geometry, check_solid

if not __debug__:
    raise SystemExit("enable assertions")

APEX = -1
SOURCE = json.loads((HERE / "disk.json").read_text())
F = frozenset


def local_map(row):
    """Identify all copies, their compulsory sides, the frame and the lists of walls."""
    n = len(row["rows"]) + 1
    tile = SOURCE["triangles"]
    hinges = SOURCE["hinges"]
    if n == 24:
        assert row["name"] in ("strict", "flat")
        assert [entry["marks"] for entry in row["paths"]] == [
            [[8, 13], [8, 11]], [[8, 13], [11, 13]], [[8, 11], [11, 13]]
        ], "wrong local contacts"
        assert row["tri"] == tile and row["cap"] == SOURCE["cap"]
        assert row["permitted"] == hinges and row["extra"] == [SOURCE["extra"]]
        expected = [] if row["name"] == "strict" else [hinges[0]]
        assert row["flat"] == expected
        return [int(not expected), 0, 0]
    k, r = divmod(n-5, 64)
    assert r == 0 and k >= 2
    m = 4*k + 2
    upper = [F((m, x, (x+1) % m)) for x in range(m)]
    lower = [F((m+1, x, (x+1) % m)) for x in range(m)]
    faces = set(upper + lower)
    assert F(row["tri"][row["cap"]]) == upper[2]
    assert upper[2] == {m, 2, 3}
    marked = {F((6, 7))}
    extras = set()
    flat_options = set()
    new = m+2
    for j in range(k):
        a = 4*j
        center = upper[a]
        for neighbor in (upper[a-1], upper[a+1], lower[a]):
            faces.remove(neighbor)
            b, c = sorted(center & neighbor)
            d, = neighbor - center
            phi = {8: d, 11: b, 13: c}
            for v in sorted(set(range(23)) - phi.keys()):
                phi[v] = new
                new += 1

            def copy(e):
                return F(phi[v] for v in e)

            assert copy(tile[SOURCE["cap"]]) == neighbor
            for t in tile:
                if copy(t) != neighbor:
                    faces.add(copy(t))
            marked.update(map(copy, hinges))
            extras.add(copy(SOURCE["extra"]))
            if j >= 2 and neighbor == lower[a]:
                flat_options.add(copy(hinges[0]))
    assert new == n-1 and set(map(F, row["tri"])) == faces
    assert set(map(F, row["permitted"])) == marked and set(map(F, row["extra"])) == extras
    flat = set(map(F, row["flat"]))
    assert flat <= flat_options
    assert row["name"] == f"prism-{k}-{len(flat)}", "wrong frame"
    assert list(map(F, row["paths"][0]["marks"])) == [F((2, m)), F((3, m))]
    assert not row["paths"][1]["marks"]
    return [k-len(flat), k-len(flat)-2]


def audit(row):
    name = row["name"]
    expected = local_map(row)
    # With positive fourth entries determinant signs can be checked directly.
    # Scaling by the lcm of all fourth entries gives integral Cartesian points.
    rows = row["rows"]
    assert all(len(r) == 4 and r[-1] > 0 and all(type(x) is int for x in r) for r in rows)
    points = dict(enumerate(rows))
    tri = list(map(F, row["tri"]))
    rim = tri.pop(row["cap"])
    assert len(set(tri)) == len(tri) and len(tri) == 2*len(points)-5
    assert set().union(*tri) == set(points)
    assert Geometry(points).support(rim) == rim
    points[APEX] = (0, 0, 0, 1)
    geom = Geometry(points)
    flat = set(map(F, row["flat"]))
    permitted = set(map(F, row["permitted"]))
    extras = set(map(F, row["extra"]))
    assert flat <= permitted and not permitted & extras
    neighbors = defaultdict(list)
    for t in tri:
        assert geom.det(APEX, *t)
        for e in combinations(t, 2):
            neighbors[F(e)].append(t)
    assert {e for e, v in neighbors.items() if len(v) == 1} == set(map(F, combinations(rim, 2)))
    assert all(1 <= len(v) <= 2 for v in neighbors.values())
    hinges = permitted | extras
    used = set()
    facets = {e | {APEX} for e in neighbors if len(neighbors[e]) == 1}
    bases = set(tri)
    for e in hinges:
        a, b = tuple(e)
        t, u = neighbors[e]
        assert not used & {t, u}
        used.update((t, u))
        x, = t - e
        y, = u - e
        # The two diagonals properly cross in central projection.
        assert geom.det(APEX, a, b, x) * geom.det(APEX, a, b, y) < 0
        assert geom.det(APEX, x, y, a) * geom.det(APEX, x, y, b) < 0
        if e in flat:
            assert geom.det(a, b, x, y) == 0, "nonflat base"
            bases.difference_update((t, u))
            bases.add(t | u)
        else:
            signs = [geom.det(x, y, r, s) for r, s in [(a, b), (b, APEX), (APEX, a)]]
            assert min(signs) > 0 or max(signs) < 0
    facets.update(bases)
    assert all(geom.support(tuple(sorted(f)[:3])) == f for f in facets)
    initial = {t | {APEX} for t in tri}
    assert check_solid(points, initial) == facets

    kept = {e for e, own in neighbors.items() if len(own) == 2 and e not in permitted}
    all_sites = set(points) - {APEX}
    while all_sites - rim:
        v = next(x for x in all_sites - rim if sum(x in e and e <= all_sites for e in kept) <= 3)
        all_sites.remove(v)
    assert len(row["paths"]) == len(expected)
    for entry, wanted in zip(row["paths"], expected):
        path = list(map(F, entry["path"]))
        assert path and len(set(path)) == len(path), "repeated cell"
        assert all(len(t) == len(raw) == 4 and t <= points.keys()
                   for t, raw in zip(path, entry["path"]))
        assert all(len(a & b) == 3 for a, b in pairwise(path)), "broken contact"
        if entry["marks"]:
            first, last = map(F, entry["marks"])
            assert first != last and first | last == rim
            assert first | {APEX} <= path[0] and last | {APEX} <= path[-1]
        assert check_solid(points, path) == facets
        surviving = {F(pair) for t in path if APEX in t for pair in combinations(t - {APEX}, 2)}
        lost = kept - surviving
        assert len(lost) == wanted == entry["loss"] and lost <= extras, "incorrect loss"
        # Reconstruct, independently of ordering, the actual disjoint changes.
        reconstructed = initial.copy()
        for e in set(neighbors) - surviving:
            assert e in hinges
            t, u = neighbors[e]
            reconstructed.remove(t | {APEX})
            reconstructed.remove(u | {APEX})
            reconstructed.update((t ^ u) | {v, APEX} for v in e)
            if e not in flat:
                reconstructed.add(t | u)
        assert reconstructed == set(path)
        print(name, len(points), "vertices,", len(path), "cells, loss", wanted, flush=True)


def negatives(records):
    """Reject corrupted witnesses without rewriting any certificate."""
    def reject(row, message):
        try:
            audit(row)
        except AssertionError as exc:
            assert str(exc) == message, (exc, message)
            print("rejected", message)
            return
        raise AssertionError("accepted " + message)

    row = deepcopy(records[0])
    row["paths"][2] = row["paths"][1]
    reject(row, "wrong local contacts")
    row = deepcopy(records[1])
    row["paths"][0]["marks"] = []
    reject(row, "wrong local contacts")
    row = deepcopy(records[3])
    row["name"] = records[2]["name"]
    reject(row, "wrong frame")
    row = deepcopy(records[1])
    row["rows"][3][-1] += 1  # Move a corner on its own ray.
    reject(row, "nonflat base")
    row = deepcopy(records[0])
    path = row["paths"][0]["path"]
    path[1] = path[0]
    reject(row, "repeated cell")
    row = deepcopy(records[0])
    path = row["paths"][0]["path"]
    j = next(i for i, cell in enumerate(path) if len(F(cell) & F(path[0])) < 3)
    path[1], path[j] = path[j], path[1]
    reject(row, "broken contact")
    row = deepcopy(records[0])
    row["paths"][0]["loss"] = 0
    reject(row, "incorrect loss")


def main():
    records = json.loads((HERE / "realizations.json").read_text())
    assert [d["name"] for d in records] == ["strict", "flat", "prism-2-0", "prism-3-1"]
    for row in records:
        audit(row)
    negatives(records)


if __name__ == "__main__":
    main()
