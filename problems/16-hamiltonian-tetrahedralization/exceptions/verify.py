"""Check the delivered traversals from their coordinates and vertex orders.

The incidence solver and example generator are not imported. The two reusable
geometry modules perform integer determinant and minimal-dependence tests.
"""

import json
import sys
from collections import Counter
from itertools import combinations, pairwise
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from attachments.check import Geometry
from crossings.solid import check_solid


def mesh(rows, path):
    cells = list(map(frozenset, path))
    assert all(len(u) == len(v) == 4 for u, v in zip(path, cells))
    assert all(len(a & b) == 3 for a, b in pairwise(cells))
    return check_solid(rows, cells)


def check(record):
    p = record["pole"]
    coords = dict(enumerate(record["rows"]))
    n = len(coords)
    assert n == p + 3
    Q = {i: coords[i] for i in range(p)}
    G = Geometry(Q)
    cycle = list(map(frozenset, record["cycle"]))
    assert len(set(cycle)) == len(cycle) == 2 * p - 4
    assert all(len(t) == 3 and t <= set(Q) for t in cycle)
    links = [u & v for u, v in pairwise(cycle + cycle[:1])]
    assert len(set(links)) == len(cycle) and all(len(e) == 2 for e in links)
    degrees = Counter(frozenset(e) for t in cycle for e in combinations(t, 2))
    assert set(degrees.values()) == {2}
    odd = {v for v in Q if sum(v in e for e in degrees) % 2}
    cap = record["cap"]
    if cap == 1:
        e, f = frozenset(record["e"]), frozenset(record["f"])
        assert all(G.support(t) == t for t in cycle)
    else:
        assert cap == 2
        e, f = frozenset((p - 4, p - 2)), frozenset((0, 2))
    assert f == links[0] and e in links and odd == e ^ f
    supports = [G.support(t) for t in cycle]
    assert None not in supports
    assert all(c == len(t) - 2 for t, c in Counter(supports).items())
    if cap == 2:
        assert {t for t in supports if len(t) > 3} == {
            frozenset(range(4)),
            frozenset(range(p - 4, p)),
        }
    # Pull at each site for which all incident facets occur in a single
    # interval. Verify that the computed far triangles really form the mesh.
    sites = []
    for i in Q:
        hits = [i in face for face in supports]
        starts = [k for k in range(len(cycle)) if hits[k - 1] and not hits[k]]
        if len(starts) != 1:
            continue
        (j,) = starts
        order = [t | {i} for t in cycle[j:] + cycle[:j] if i not in G.support(t)]
        assert mesh(Q, order) == set(supports)
        sites.append(i)
    assert len(sites) >= 4

    old, new = (list(map(frozenset, record[key])) for key in ("old", "new"))
    assert len(old) == cap + 2 and old[0] == new[0] and old[-1] == new[-1]
    assert old[1:-1] == [t | {p} for t in reversed(cycle[:cap])]
    assert new[1:-1] == [t | {p} for t in cycle[cap:]]
    assert all(len(t) == 4 for t in record["new"] + record["old"])
    marks = list(map(frozenset, record["marks"]))
    assert marks == [links[cap - 1], links[-1]]
    if cap == 2:
        assert not marks[0] & marks[1]
    for seq in (old, new):
        assert [seq[0] & seq[1], seq[-2] & seq[-1]] == [u | {p} for u in marks]
    host = set().union(*old)
    section = set().union(*cycle[:cap])
    assert host & set(Q) == section
    assert frozenset(section) in mesh({i: coords[i] for i in host}, old)
    facets = mesh(coords, new)
    assert supports[0] == section
    H = Geometry(coords)
    x = list(cycle[0])
    a = H.det(*x, p)
    assert a and all(H.det(*x, v) * a > 0 for v in host - section)
    assert all(H.det(*x, v) * a < 0 for v in set(Q) - section)
    boundary = [u for u in degrees if u <= section and (cap == 1 or u != f)]
    assert len(boundary) == cap + 2
    for side in boundary:
        assert sum(side <= face for face in facets) == 2
    print(record["name"], "sites", p, "pulls", len(sites), "splice", len(old), len(new))


def disk():
    # Count the paths on the ten-site example by explicit vertex sequences.
    triangles = "012 023 034 041 145 156 162 267 278 283 385 354 589 596 697 798"
    D = [set(t) for t in triangles.split() if not set("38") <= set(t)]
    L = [[j for j, g in enumerate(D) if len(f & g) == 2] for f in D]
    owners = []
    for e in ("35", "58", "82", "23"):
        (u,) = [i for i, f in enumerate(D) if set(e) <= f]
        owners.append(u)

    def count(a, b, seen):
        if a == b:
            return int(len(seen) == len(D))
        return sum(count(j, b, seen | {j}) for j in L[a] if j not in seen)

    out = [count(i, j, {i}) for i, j in combinations(owners, 2)]
    assert out == [2, 2, 0, 0, 2, 2]
    print("disk", out)


def flat():
    labels = "ABCDPLRW"
    points = [
        (-5, 0, 0),
        (0, -5, 0),
        (5, 0, 0),
        (0, 5, 0),
        (0, 0, 5),
        (-2, -2, 2),
        (2, -2, 2),
        (2, 2, 2),
    ]
    rows = {i: (*u, 1) for i, u in zip(labels, points)}
    host = ["LABP", "ABCP", "RBCP"]
    far = ["APD", "ACD", "CDW", "PDW", "PCW"]
    child = ["ACD", "ADP", "CDW", "DPW", "CPW", "ACP"]
    outside = {v: rows[v] for v in "ACDPW"}
    assert mesh(outside, ["ACDP", "CDPW"]) == set(map(frozenset, child))
    assert frozenset("ACP") in mesh({v: rows[v] for v in "ABCPLR"}, host)
    bad = ["B" + s for s in far]
    H = Geometry(rows)
    assert [i for i, c in enumerate(bad) if not H.det(*c)] == [1]
    assert set(bad[0]) & set(bad[2]) == set("BD")
    repaired = ["LABP", "PABD", "BWPD", "BWCD", "BWCP", "RBCP"]
    assert frozenset("ABCD") in mesh(rows, repaired)
    print(
        "flat",
        "host",
        len(host),
        "replacement",
        len(repaired) - 2,
        "complete",
        len(repaired),
    )


if __name__ == "__main__":
    disk()
    flat()
    data = json.loads(Path(__file__).with_name("meshes.json").read_text())
    assert len(data) == len({r["name"] for r in data}) == 14
    for row in data:
        check(row)
