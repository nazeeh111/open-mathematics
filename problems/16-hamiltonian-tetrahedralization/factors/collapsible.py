"""Construct a collapsible dual in general position or with a guarded first tetrahedron."""

import argparse
import json
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from runpy import run_path

SEARCH = run_path(str(Path(__file__).resolve().parents[1] / "hard-search/search.py"))
Geometry, dual = SEARCH["Geometry"], SEARCH["dual"]


def edge(a, b):
    return tuple(sorted((a, b)))


def triangle_fill(vertices, odd):
    pairs = {edge(a, b) for a, b in combinations(vertices, 2)}
    if odd:
        assert len(odd) == 2
        pairs.remove(edge(*odd))
    return pairs


def cone_fill(cells, tree, odd):
    # Indices 0,...,h-1 for new tets, and -1 for the contracted old mesh.
    result = set()
    for leaf in range(len(cells) - 1, 1, -1):
        result.add((-1, leaf))
        if leaf not in odd:
            result.add(edge(leaf, tree[leaf]))
            odd.symmetric_difference_update([tree[leaf]])
        odd.discard(leaf)
        odd.symmetric_difference_update([-1])
    result.update(triangle_fill([-1, 0, 1], odd))
    return result


def visible_tree(cells):
    graph = dual(cells)
    order = [0]
    indices = {0: 0}
    parents = {}
    for current in order:
        for neighbor in sorted(graph[current]):
            if neighbor not in indices:
                index = len(order)
                indices[neighbor] = index
                parents[index] = indices[current]
                order.append(neighbor)
    assert len(order) == len(cells), "disconnected visible patch"
    return [cells[i] for i in order], parents


def construct(points):
    if any(len(p) != 3 or any(type(x) is not int for x in p) for p in points):
        raise ValueError("expected integer triples")
    geo = Geometry(points)
    if len(points) < 4 or geo.side((0, 1, 2), 3) == 0:
        raise ValueError("the first four labels must form a tetrahedron")
    for a, b, c, d in combinations(range(len(points)), 4):
        face = (a, b, c)
        if geo.side(face, d) == 0:
            signs = [geo.side(face, i) for i in range(4)]
            if not min(signs) < 0 < max(signs):
                raise ValueError("the first tetrahedron must straddle each four-point plane")
    cells = {(0, 1, 2, 3)}
    steps = []
    for vertex in range(4, len(points)):
        owners = defaultdict(list)
        for t in cells:
            for face in combinations(t, 3):
                owners[face].append(t)
        visible = {}
        for f, group in sorted(owners.items()):
            if len(group) == 1:
                t = group[0]
                (opposite,) = set(t) - set(f)
                if geo.side(f, opposite) * geo.side(f, vertex) < 0:
                    visible[tuple(sorted((*f, vertex)))] = t
        if not visible:
            raise ValueError("input point is not extreme")
        if len(visible) == 1:
            added, host = next(iter(visible.items()))
            new = geo.flip(host, added)
            if new is None:
                raise ValueError("single-facet attachment is not strictly flippable")
            cells.remove(host)
            cells.update(new)
            steps.append(("flip", host, new))
        else:
            ordered, parents = visible_tree(list(visible))
            cells.update(visible)
            steps.append(("place", ordered, parents, visible))
    counts = Counter(f for t in cells for f in combinations(t, 3))
    if {i for f, n in counts.items() if n == 1 for i in f} != set(range(len(points))):
        raise ValueError("all input labels must be extreme")
    return sorted(cells), steps


def fill(steps, odd):
    # Pass parity requirements back to each old mesh, then lift its filling.
    odd = set(odd)
    if len(odd) % 2:
        raise ValueError("even number of odd cells required")
    pending = []
    for step in reversed(steps):
        if step[0] == "flip":
            _, host, new = step
            demand = odd.intersection(new)
            odd.difference_update(new)
            if len(demand) % 2:
                odd.add(host)
            pending.append((step, demand))
        else:
            _, ordered, parents, visible = step
            demand = {i for i, t in enumerate(ordered) if t in odd}
            odd.difference_update(ordered)
            if len(demand) % 2:
                demand.add(-1)
            chosen = set()
            for i, j in cone_fill(ordered, parents, demand):
                if i == -1:
                    old = visible[ordered[j]]
                    odd.symmetric_difference_update([old])
                    chosen.add(edge(old, ordered[j]))
                else:
                    chosen.add(edge(ordered[i], ordered[j]))
            pending.append((step, chosen))
    assert not odd
    result = set()
    for step, data in reversed(pending):
        if step[0] == "place":
            result.update(data)
        else:
            _, host, new = step
            remainder = set(data)
            for e in tuple(result):
                if host in e:
                    (other,) = set(e) - {host}
                    (receiving,) = (t for t in new if len(set(other) & set(t)) == 3)
                    result.remove(e)
                    result.add(edge(receiving, other))
                    remainder.symmetric_difference_update([receiving])
            result.update(triangle_fill(new, remainder))
    return result


def verify(cells, edges, odd):
    neighbors = {t: set() for t in cells}
    for a, b in edges:
        assert len(set(a) & set(b)) == 3
        neighbors[a].add(b)
        neighbors[b].add(a)
    assert {t for t, ns in neighbors.items() if len(ns) % 2} == set(odd)
    seen = {cells[0]}
    queue = list(seen)
    while queue:
        for n in neighbors[queue.pop()] - seen:
            seen.add(n)
            queue.append(n)
    assert seen == set(cells)


def run(points, all_parities=False, requested=()):
    cells, steps = construct(points)
    sets = (
        (
            [cells[i] for i in ids]
            for n in range(0, len(cells) + 1, 2)
            for ids in combinations(range(len(cells)), n)
        )
        if all_parities
        else [[cells[i] for i in requested]]
    )
    count = 0
    for odd in sets:
        edges = fill(steps, odd)
        verify(cells, edges, odd)
        count += 1
    return {
        "vertices": len(points),
        "cells": cells,
        "single_facet_flips": sum(s[0] == "flip" for s in steps),
        "multi_facet_insertions": sum(s[0] == "place" for s in steps),
        "parities_checked": count,
        "edges": [[cells.index(a), cells.index(b)] for a, b in sorted(edges)],
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=Path)
    parser.add_argument("--odd", nargs="*", type=int, default=[])
    args = parser.parse_args()
    if args.input:
        raw = json.loads(args.input.read_text())
        print(
            json.dumps(
                run(
                    raw["vertices"] if isinstance(raw, dict) else raw,
                    requested=args.odd,
                )
            )
        )
    else:
        for order, all_sets in [
            ([0, 1, 2, 3, 4, 5, 6], True),
            ([0, 3, 5, 6, 2, 4, 1], True),
            (list(range(26)), False),
        ]:
            report = run([(i, i * i, i**3) for i in order], all_sets)
            print(
                json.dumps(
                    {
                        k: len(v) if k == "cells" else v
                        for k, v in report.items()
                        if k != "edges"
                    }
                )
            )
