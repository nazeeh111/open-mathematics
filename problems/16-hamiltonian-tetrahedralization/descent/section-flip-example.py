"""Exact flip distance to a triangular section of a capped octahedron.

Label the cap tip x=6 and its stacking face ABC=012. The other three
vertices 3,4,5 lie strictly beyond that face when viewed from x. Each
spoke 63,64,65 crosses the open triangular section, so none can remain
when 012 is a mesh face. Only a 3-to-2 flip can remove an edge, one edge
per move. Initially the only interior edges are these three spokes and
each has four incident cells. The first move must therefore be forward.
This gives the lower bound four; the sequence below attains it.
"""

import sys
from collections import Counter, deque
from itertools import combinations, pairwise, product
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from two_facets import facets

oracle = run_path(str(ROOT / "obstruction/enumerate.py"))
points = [
    (3, 0, 0),
    (-1, 3, -1),
    (0, -1, 3),
    (-3, 0, 0),
    (-1, -4, 0),
    (0, -1, -3),
    (3, 1, 1),
]
outer = frozenset((0, 1, 2))
tip = 6


def circuits():
    moves = []
    for labels in combinations(range(7), 5):
        signs = [
            (-1) ** i
            * oracle["orient"](*(points[k] for k in labels[:i] + labels[i + 1 :]))
            for i in range(5)
        ]
        assert all(signs)
        sides = [
            frozenset(
                frozenset(labels) - {k}
                for k, s in zip(labels, signs)
                if s * direction > 0
            )
            for direction in (1, -1)
        ]
        assert sorted(map(len, sides)) == [2, 3]
        moves.extend([tuple(sides), tuple(sides[::-1])])
    return moves


def has_section(mesh):
    return any(outer <= t for t in mesh)


def next_round(mesh, moves, parallel):
    legal = [(before, after) for before, after in moves if before <= mesh]
    for count in range(1, (len(mesh) // 2 if parallel else 1) + 1):
        for group in combinations(legal, count):
            used = frozenset.union(*(before for before, after in group))
            if len(used) != sum(len(before) for before, after in group):
                continue
            added = frozenset.union(*(after for before, after in group))
            yield (mesh - used) | added


def distances(start, moves, parallel):
    lookup = {start: 0}
    queue = deque([start])
    while queue:
        current = queue.popleft()
        for nxt in next_round(current, moves, parallel):
            if nxt not in lookup:
                lookup[nxt] = lookup[current] + 1
                queue.append(nxt)
    return lookup


def labels(*tets):
    return frozenset(frozenset(map(int, t)) for t in tets)


def main():
    ori = oracle["orient"]
    assert all(ori(*(points[i] for i in t)) for t in combinations(range(7), 4))
    octa = {frozenset(f) for f in product((0, 3), (1, 4), (2, 5))}
    assert set(facets(points[:6])) == octa
    hull = (octa - {outer}) | {frozenset((*e, tip)) for e in combinations(outer, 2)}
    assert set(facets(points)) == hull
    start = frozenset(f | {tip} for f in hull if tip not in f)
    counts = Counter(frozenset(e) for t in start for e in combinations(t, 2))
    boundary = {frozenset(e) for f in hull for e in combinations(f, 2)}
    assert {e: n for e, n in counts.items() if e not in boundary} == {
        frozenset((tip, i)): 4 for i in (3, 4, 5)
    }
    moves = circuits()
    # Each spoke meets the relative interior of 012 by the affine circuit
    # on its two tips and the three corners of that face.
    for i in (3, 4, 5):
        two = frozenset(outer | {v} for v in (i, tip))
        assert any(before == two for before, after in moves)

    named = [
        (labels("3456", "0456"), labels("0345", "0346", "0356")),
        (labels("0156", "1356", "0356"), labels("0136", "0135")),
        (labels("2346", "0246", "0346"), labels("0234", "0236")),
        (labels("0136", "0236", "1236"), labels("0126", "0123")),
    ]
    current = start
    for before, after in named:
        assert (before, after) in moves and before <= current and not after & current
        current = (current - before) | after
        assert oracle["path_in_dual"](sorted(current, key=sorted)) is not None
    assert has_section(current)
    assert not named[1][0] & named[2][0]
    for mesh in (start, current):
        path = oracle["path_in_dual"](sorted(mesh, key=sorted))
        assert set(path) == mesh and len(path) == len(mesh)
        assert all(len(x & y) == 3 for x, y in pairwise(path))
        print("Hamiltonian path:", " ".join("".join(map(str, sorted(t))) for t in path))

    # Independent whole-hull enumeration also checks completeness of the
    # computed flip components and the list of eligible endpoints.
    tets, compatible, interior, incidence = oracle["complex_data"](points)
    all_meshes = {
        frozenset(frozenset(tets[i]) for i in mesh)
        for mesh in oracle["triangulations"](compatible, interior, incidence)
    }
    targets = {mesh for mesh in all_meshes if has_section(mesh)}
    for parallel, expected in ((False, 4), (True, 3)):
        dist = distances(start, moves, parallel)
        assert set(dist) == all_meshes and min(dist[t] for t in targets) == expected
        print("Parallel depth" if parallel else "Sequential distance", expected)
    print(f"{len(all_meshes)} triangulations, {len(targets)} exposing 012.")


if __name__ == "__main__":
    main()
