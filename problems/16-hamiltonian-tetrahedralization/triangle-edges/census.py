"""Independent census of plantri -pc3m3a output on the standard input."""
from collections import Counter
from itertools import combinations
import sys

from cones import build, trials, parity
from check import validate

if not __debug__:
    raise RuntimeError("run without -O")


def facets_of(rot):
    remaining = {(u, v) for u, row in enumerate(rot) for v in row}
    count = len(remaining)
    faces = []
    while remaining:
        start = min(remaining)
        u, v = start
        polygon = []
        while True:
            remaining.remove((u, v))
            polygon.append(u)
            u, v = v, rot[v][rot[v].index(u)-1]
            if (u, v) == start:
                break
        assert len(set(polygon)) == len(polygon)
        faces.append(polygon)
    assert len(rot) + len(faces) == count // 2 + 2
    return faces


def table(rows):
    # A single common edge means two common vertices. To test two edges
    # fix one pair in the first triangle and intersect the leftover triples.
    triples = {frozenset((i, j, k))
               for i, r in enumerate(rows) for j, k in combinations(r, 2)
               if j > i and k > i and k in rows[j]}
    if not triples:
        return 0
    if len(frozenset.intersection(*triples)) >= 2:
        return 1
    for e in combinations(next(iter(triples)), 2):
        other = [t for t in triples if not t.issuperset(e)]
        if len(frozenset.intersection(*other)) >= 2:
            return 2
    return 3


def check_faces(faces, record):
    assert validate(faces, record) == len(record["tetrahedra"])
    cells = [set(v) for v in record["tetrahedra"]]
    if record["cycle"]:
        assert len(cells) >= 3 and len(cells[-1] & cells[0]) == 3
    for e, t in zip(record["ports"], (cells[0], cells[-1])):
        assert set(e) <= t


def census(stream):
    numbers = Counter()
    modes = Counter()
    calls = Counter()
    for line in stream:
        n, code = line.split()
        n = int(n)
        rows = [[ord(x)-97 for x in row] for row in code.split(",")]
        assert len(rows) == n
        tau = table(rows)
        numbers[n, tau] += 1
        if tau > 2:
            continue
        faces = facets_of(rows)
        data = next(trials(faces))
        solution = build(data)
        check_faces(faces, solution)
        modes[solution["method"], len(solution.get("contracted", ())),
              "cycle" if solution["cycle"] else "path"] += 1
        if tau:
            continue
        assert solution["cycle"] and len(rows[solution["apex"]]) == 3
        nxt = build(next(trials(faces, solution["apex"])))
        assert nxt["cycle"] and nxt["apex"] != solution["apex"]
        check_faces(faces, nxt)
        p, disk, boundary, rim, kept, order, removed = data
        assert not removed and p == solution["apex"]
        for pair in combinations(boundary, 2):
            check_faces(faces, build(data, pair))
            calls["marked pairs"] += 1
        for size in range(0, len(disk)+1, 2):
            for demand in combinations(range(len(disk)), size):
                parity(disk, rim, kept, order, demand=demand)
                calls["parity sets"] += 1
    print("n, all, tau 0, tau 1, tau 2, tau > 2")
    for n in sorted({n for n, _ in numbers}):
        counts = [numbers[n, k] for k in range(4)]
        print(n, sum(counts), *counts)
    print("total", sum(numbers.values()), "eligible", sum(modes.values()))
    print(sorted(modes.items()))
    print(sorted(calls.items()))


if __name__ == "__main__":
    census(sys.stdin)
