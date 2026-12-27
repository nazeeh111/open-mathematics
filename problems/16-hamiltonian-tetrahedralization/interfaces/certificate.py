"""Construct the 23-site example and the certificate consumed by Lean.

Reads existing rotation data and compares with the distributed JSON.
Use --write only to regenerate that file. Python 3.10+, no packages.
"""
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
HINGES = [(7, 9), (8, 10), (9, 12), (8, 14), (9, 20)]
EXTRA = (0, 1)
CAP = 19
SHELL = [12, 10, 7, 4, 1, 2, 0, 3, 5, 6, 14, 20, 17, 22, 18, 19, 9, 16, 15, 21]
DISK = HERE / "disk.json"


def triangles():
    # Row 157 in McKay's nonham42m4 data, as stored with the ladder paper.
    data = (HERE.parent / "ladders" / "catalogue.txt").read_text().splitlines()
    row, = [s for s in data if s.startswith("157 42 ")]
    a = list(map(int, row.split()[2:]))
    assert len(a) == 126
    N = [a[i:i+3] for i in range(0, len(a), 3)]
    label = {}
    k = 0
    for i, nb in enumerate(N):
        for j in nb:
            x, y = i, j
            if (x, y) in label:
                continue
            while (x, y) not in label:
                label[x, y] = k
                x, y = y, N[y][(N[y].index(x) + 1) % 3]
            assert (x, y) == (i, j)
            k += 1
    assert k == 23
    return [[label[i, j] for j in nb] for i, nb in enumerate(N)]


def tiles(faces, edges):
    jobs = []
    reserved = set()
    for side in edges:
        pair = [i for i, f in enumerate(faces) if set(side) <= set(f)]
        assert len(pair) == 2 and not (reserved & set(pair)) and CAP not in pair
        reserved.update(pair)
        jobs.append(pair)
    return jobs + [[i] for i in range(len(faces)) if i not in reserved]


def frontier(T, side):
    return sorted({w for f in T if set(side).intersection(f) for w in f if w not in side})


def conflict_proof(T, groups):
    """Branch on site colors. Record unit reasons, mixed tiles and vertex cuts."""
    V = set(range(23))
    neighbors = {x: set(frontier(T, [x])) for x in V}
    base = [[(8, True)], [(11, False)], [(13, False)]]
    for indices in groups:
        sites = sorted({v for i in indices for v in T[i]})
        for b in (True, False):
            base.append([(x, b) for x in sites])
    cuts = []
    clauses = base[:]

    def add_cut(c, assignment):
        possible = {x for x in V if assignment.get(x, c) == c}
        todo = [8 if c else 13]
        reach = set(todo)
        for x in todo:
            for y in sorted(neighbors[x] & (possible - reach)):
                reach.add(y)
                todo.append(y)
        isolated = sorted(x for x in possible - reach if assignment.get(x) == c)
        if isolated:
            zone = sorted(possible - reach)
            q = isolated[0]
            cuts.append([zone, q, c, frontier(T, zone)])
            clauses.append([(q, not c)] + [(v, c) for v in cuts[-1][-1]])
            return [len(clauses) - 1]
        return None

    def branch(a):
        # Order affects only proof size. No solver result is trusted.
        weights = [0] * 23
        for i, clause in enumerate(clauses):
            if any(a.get(v) == c for v, c in clause):
                continue
            left = [(v, c) for v, c in clause if v not in a]
            if not left:
                return [i]
            if len(left) == 1:
                v, c = left[0]
                return [i, 2*v + int(not c), branch(a | {v: c})]
            for v, _ in left:
                weights[v] += 64 >> len(left)
        for b in (True, False):
            found = add_cut(b, a)
            if found:
                return found
        assert len(a) < 23, a
        v = max(sorted(V - set(a)), key=weights.__getitem__)
        return [v, branch(a | {v: True}), branch(a | {v: False}), 0]

    tree = branch({})

    def size(t):
        if len(t) == 1:
            return 1
        if len(t) == 3:
            return 1 + size(t[2])
        return 1 + size(t[1]) + size(t[2])

    print(f"{len(base)} initial clauses, {len(cuts)} cuts, {size(tree)} proof nodes")
    return cuts, tree


def main():
    T = triangles()
    assert T[CAP] == [8, 13, 11]
    jobs = tiles(T, HINGES)
    assert len(jobs) == 37
    cuts, tree = conflict_proof(T, jobs)
    record = dict(triangles=T, cap=CAP, hinges=HINGES, extra=EXTRA, peel=SHELL,
                  groups=jobs, cuts=cuts, proof=tree,
                  masks={"13": 4892211, "11": 969365, "extra": 4539192, "flat": 4539313})
    text = json.dumps(record, separators=(",", ":")) + "\n"
    if sys.argv[1:] == ["--write"]:
        DISK.write_text(text)
    else:
        assert not sys.argv[1:]
        assert DISK.read_text() == text


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("enable assertions")
    main()
