"""Hamilton cycle of the boundary dual of every matching-expanded prism graph.

Port labels 0,...,m-1 denote the upper facets on successive rim sides and
m,...,2m-1 the lower ones. Each mark adds a fresh hull vertex past exactly
the two matched facets. The emitted cycle consists of the actual triangular
facets, including all four replacements at every marked edge.
"""

import argparse
import json
import random
from collections import Counter
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path


def cycle(m, marks):
    if m < 3:
        raise ValueError("expected at least three rim vertices")

    def port(layer, i):
        return m * layer + i % m

    old = [frozenset((m + layer, i, (i + 1) % m)) for layer in (0, 1) for i in range(m)]
    boundary = set(old)
    mate = {}
    tips = {}
    for new, pair in enumerate(marks, m + 2):
        u, v = pair
        if (
            not (0 <= u < 2 * m and 0 <= v < 2 * m)
            or u in mate
            or v in mate
            or len(old[u] & old[v]) != 2
        ):
            raise ValueError("marks must match distinct adjacent facets")
        mate[u] = v
        mate[v] = u
        tips[u] = tips[v] = new
        boundary.difference_update([old[u], old[v]])
        for f in (old[u], old[v]):
            boundary.update(
                frozenset((*edge, new))
                for edge in combinations(f, 2)
                if set(edge) != old[u] & old[v]
            )

    def owner(v, neighbor):
        # The sole surviving owner of the old edge with this neighbor.
        if v not in mate:
            return old[v]
        assert mate[v] != neighbor
        return (old[v] & old[neighbor]) | {tips[v]}

    def horizontal(layer, i):
        return mate.get(port(layer, i)) == port(layer, i + 1)

    def square(layer, i):
        j = port(layer, i)
        k = port(layer, i + 1)
        return (
            owner(j, port(layer, i - 1)),
            owner(j, port(1 - layer, i)),
            owner(k, port(1 - layer, i + 1)),
            owner(k, port(layer, i + 2)),
        )

    edges = set()

    def add(*path):
        edges.update(frozenset((x, y)) for x, y in pairwise(path))

    def erase(x, y):
        edges.remove(frozenset((x, y)))

    vertical = [i for i in range(m) if mate.get(i) == m + i]
    doubled = [i for i in range(m) if horizontal(0, i) and horizontal(1, i)]
    if vertical or doubled or not marks:
        for layer in (0, 1):
            for i in range(m):
                j = port(layer, i)
                k = port(layer, i + 1)
                if horizontal(layer, i):
                    add(*square(layer, i))
                else:
                    add(owner(j, k), owner(k, j))
                if i in vertical:
                    add(owner(j, port(layer, i - 1)), owner(j, port(layer, i + 1)))
        if vertical:
            i = vertical[0]
            block = []
            for layer in (0, 1):
                v = port(layer, i)
                L, R = (owner(v, port(layer, i + d)) for d in (-1, 1))
                erase(L, R)
                block.append((L, R))
            for x, y in zip(*block):
                add(x, y)
            case = "vertical"
        else:
            i = doubled[0] if doubled else 0
            block = []
            for layer in (0, 1):
                u, v = (
                    owner(port(layer, i + d), port(1 - layer, i + d)) for d in (0, 1)
                )
                erase(u, v)
                block.append((u, v))
            for x, y in zip(*block):
                add(x, y)
            case = "double" if doubled else "empty"
    else:
        gap = None
        if m % 2 == 0:
            selected = [set(range(layer, m, 2)) for layer in (0, 1)]
            case = "even"
        else:
            gap = next(i for i in range(m) if (i in mate) != ((m + i) in mate))
            used_layer = 0 if gap in mate else 1
            others = [(gap + j) % m for j in range(1, m)]
            selected = [set(), set()]
            selected[used_layer] = set(others[::2])
            selected[1 - used_layer] = set(others[1:-1:2]) | {(gap - 1) % m, gap}
            case = "odd"
        for i in range(m):
            if i != gap:
                add(owner(i, m + i), owner(m + i, i))
        for layer in (0, 1):
            for i in range(m):
                j = port(layer, i)
                k = port(layer, i + 1)
                if not horizontal(layer, i):
                    if i in selected[layer]:
                        add(owner(j, k), owner(k, j))
                    continue
                L, A, B, R = square(layer, i)
                if i == gap:
                    add(B, A, L, R)
                elif (i + 1) % m == gap:
                    add(A, B, R, L)
                elif i in selected[layer]:
                    add(A, L, R, B)
                else:
                    add(L, A)
                    add(B, R)

    adj = {t: [] for t in boundary}
    for edge in edges:
        x, y = edge
        assert len(x & y) == 2
        adj[x].append(y)
        adj[y].append(x)
    assert all(len(row) == 2 for row in adj.values())
    start = min(boundary, key=sorted)
    path = [start]
    prev = None
    v = start
    while True:
        xs = [w for w in adj[v] if w != prev]
        nxt = min(xs, key=sorted)
        if nxt == start:
            break
        path.append(nxt)
        prev, v = v, nxt
    assert len(path) == len(set(path)) == len(boundary) == 2 * m + 2 * len(marks)
    assert set(path) == boundary and all(
        len(x & y) == 2 for x, y in pairwise(path + path[:1])
    )
    return case, path


def pulling_path(boundary_cycle):
    # A leaf of either chord subdivision of the Hamiltonian circuit gives
    # an apex whose incident facets form one proper contiguous interval.
    n = len(boundary_cycle)
    incidence = {}
    for i, t in enumerate(boundary_cycle):
        for v in t:
            incidence.setdefault(v, set()).add(i)
    for v, positions in sorted(incidence.items()):
        ends = [(i + 1) % n for i in positions if (i + 1) % n not in positions]
        if len(ends) != 1:
            continue
        start = ends[0]
        bases = [boundary_cycle[(start + i) % n] for i in range(n - len(positions))]
        assert set(bases) == {t for t in boundary_cycle if v not in t}
        path = [t | {v} for t in bases]
        assert all(len(t) == 4 for t in path) and all(
            len(x & y) == 3 for x, y in pairwise(path)
        )
        return v, path
    raise AssertionError("no interval apex")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "orders",
        type=int,
        nargs="*",
        help="verify all labelled matchings (default 3 through 8)",
    )
    parser.add_argument(
        "--witness",
        type=Path,
        help="write the nonagon example's ordered boundary cycle",
    )
    args = parser.parse_args()
    pattern = run_path(str(Path(__file__).with_name("marked-prism.py")))["pattern"]
    totals = Counter()
    for m in args.orders or range(3, 9):
        edges, matchings = pattern(m)
        by_case = Counter()
        for ids in matchings:
            used = [edges[i] for i in ids]
            case, order = cycle(m, used)
            pulling_path(order)
            by_case[case] += 1
        totals.update(by_case)
        print(f"m={m}: {sum(by_case.values())} labelled matchings, {dict(by_case)}")
    edges, _ = pattern(9)
    marks = [edges[i] for i in (0, 3, 6, 9, 12, 15, 20, 23, 26)]
    _, nonagon = cycle(9, marks)
    apex, path = pulling_path(nonagon)
    if args.witness:
        args.witness.write_text(
            json.dumps(
                {
                    "rim_size": 9,
                    "marks": marks,
                    "cycle": [sorted(t) for t in nonagon],
                    "pulling_apex": apex,
                    "tetrahedron_path": [sorted(t) for t in path],
                }
            )
            + "\n"
        )
    rng = random.Random(823)
    for m in (15, 24, 71, 120):
        edges, _ = pattern(m)
        for _ in range(30):
            rng.shuffle(edges)
            marks = []
            used = set()
            for edge in edges:
                if not used.intersection(edge) and rng.randrange(4):
                    marks.append(edge)
                    used.update(edge)
            _, row = cycle(m, marks)
            pulling_path(row)
    print(
        f"{sum(totals.values())} exhaustively checked markings plus 120 seeded stress cases."
    )
