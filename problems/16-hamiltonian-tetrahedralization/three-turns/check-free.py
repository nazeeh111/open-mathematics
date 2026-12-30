"""Check the other endpoint for the optional intermediate-count argument.

Run python3 -B check-free.py CATALOGUE after check-seven.py. No graph
search is repeated. Both input files use the same labels and point format.
"""
import argparse
import json
import runpy
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled, without -O.")

HERE = Path(__file__).resolve().parent
shared = runpy.run_path(str(HERE / "check-seven.py"))
plane_graph = shared["plane_graph"]
area, tips = shared["area"], shared["tips"]
normal, dot = shared["normal"], shared["dot"]
M, D = shared["HEIGHT"], shared["STEP"]


def verify(row, triangles, edges, parameter, expected):
    cap = row["cap"]
    m = len(cap)
    assert len(triangles) == 2*m-4
    assert all(len(p) == 3 and all(type(x) is int for x in p) for p in cap)
    assert all(0 <= z < M for x, y, z in cap)
    opening = row["F"]
    assert tuple(i for i, p in enumerate(cap) if p[2] == 0) == triangles[opening]
    q = [(x, y, 1, M-z) for x, y, z in cap]
    p = (parameter, 0, 0, D)
    xy = [(D*x+parameter*z, D*y) for x, y, z in cap]
    lifted = [(x, y, cap[i][2], 1) for i, (x, y) in enumerate(xy)]
    for tri in combinations(range(m), 3):
        h = normal(*(q[v] for v in tri))
        assert dot(h, p) and area(*(xy[v] for v in tri))
        assert all(dot(h, q[j]) != 0 for j in range(tri[-1]+1, m))
    for i, tri in enumerate(triangles):
        h = normal(*(q[v] for v in tri))
        sign = dot(h, p)
        assert all((dot(h, q[j])*sign < 0) == (i == opening)
                   for j in range(m) if j not in tri)
        if i == opening:
            continue
        # Every nonincident lifted point is strictly below this plane.
        f = normal(*(lifted[v] for v in tri))
        assert all(dot(f, lifted[j])*f[2] < 0 for j in range(m) if j not in tri)
    found = set()
    for e, pair in edges.items():
        if opening in pair:
            continue
        a, b = e
        u, v = tips(e, pair, triangles)
        assert area(xy[a], xy[b], xy[u])*area(xy[a], xy[b], xy[v]) < 0
        if area(xy[u], xy[v], xy[a])*area(xy[u], xy[v], xy[b]) < 0:
            found.add(e)
    candidates = set(map(tuple, row["candidates"]))
    assert found & candidates == expected
    return len(found)


def main(path):
    def rows(name):
        records = json.loads((HERE / name).read_text())
        result = {(r["label"], r["n"], r["F"]): r for r in records}
        assert len(result) == len(records) == 7
        return result

    rotations = {}
    for line in path.read_text().splitlines():
        if line.strip():
            label, n, *raw = map(int, line.split())
            rotations[label, n] = raw
    left, right = rows("singular.json"), rows("all-free.json")
    assert left.keys() == right.keys() == shared["ORDERS"].keys()
    for key, r in left.items():
        label, n, opening = key
        _, triangles, edges = plane_graph(n, rotations[label, n])
        cand = set(map(tuple, r["candidates"]))
        minimum = min(sum(v in t for t in triangles)
                      for v in set().union(*cand)-set(triangles[opening]))
        assert minimum >= 5
        before = verify(r, triangles, edges, -1, set())
        after = verify(dict(right[key], candidates=r["candidates"]),
                       triangles, edges, 0, cand)
        print(key, "common single choices 0 to", len(cand),
              "minimum off-rim degree", minimum, "free totals", before, after)


if __name__ == "__main__":
    cli = argparse.ArgumentParser()
    cli.add_argument("catalogue", type=Path)
    main(cli.parse_args().catalogue)
