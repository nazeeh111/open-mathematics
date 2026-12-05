"""Construct a Hamiltonian cell path for every matching on a bipyramid's facet prism."""

import argparse
import json
import random
from collections import Counter
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path


def tet(*vs):
    return frozenset(vs)


def construct(m, marks):
    if m < 3:
        raise ValueError("at least three rim vertices required")
    marks = [tuple(sorted(e)) for e in marks]
    if any(not (0 <= a < b < 2 * m) for a, b in marks):
        raise ValueError("invalid port labels")
    poles = (m, m + 1)

    def facet(port):
        return tet(poles[port // m], port % m, (port + 1) % m)

    mate = {}
    exposed = {}
    for new, (a, b) in enumerate(marks, m + 2):
        if a in mate or b in mate or len(facet(a) & facet(b)) != 2:
            raise ValueError("not a prism matching")
        mate[a], mate[b] = b, a
        exposed[a] = facet(a) | {new}
        exposed[b] = facet(b) | {new}
    verts = sorted(i for i in range(m) if mate.get(i) == i + m)

    def port(layer, i):
        return layer * m + (i % m)

    def horizontal(layer, i):
        return mate.get(port(layer, i)) == port(layer, i + 1)

    doubled = [(i + 1) % m for i in range(m) if horizontal(0, i) and horizontal(1, i)]

    def detour(layer, i, j):
        left, right = port(layer, i), port(layer, j)
        assert mate[left] == right
        return [exposed[left], exposed[right]]

    central = set()

    def pair(i, j, k):
        layers = [tet(p, i, j, k) for p in poles]
        central.update(layers)
        return layers

    if len(verts) >= 2:
        # Ears in a boundary interval extend independently at each pole.
        chains = []
        for j, start in enumerate(verts):
            stop = verts[(j + 1) % len(verts)]
            arms = [[exposed[port(l, start)]] for l in (0, 1)]
            i = (start + 1) % m
            while i != stop:
                nxt = (i + 1) % m
                layers = pair(start, i, nxt)
                for layer in (0, 1):
                    arms[layer].append(layers[layer])
                    if horizontal(layer, i):
                        arms[layer].extend(detour(layer, i, nxt))
                i = nxt
            chains.append(arms[0][::-1] + arms[1])
        if len(verts) == 2:
            path = chains[0] + chains[1][::-1]
        else:
            # A fan in the remaining polygon. Each side carries a chain
            # directed from its upper end to its lower end.
            columns = [
                pair(verts[0], verts[i], verts[i + 1]) for i in range(1, len(verts) - 1)
            ]
            per_column = [[i] for i in range(1, len(verts) - 1)]
            per_column[0].insert(0, 0)
            per_column[-1].append(len(verts) - 1)
            layer = 0
            path = []
            for i, (cells, batch) in enumerate(zip(columns, per_column)):
                selected = list(batch)
                if i == 0:
                    extra = chains[selected.pop(0)]
                    path.extend(extra[::-1])
                active = chains[selected.pop(0)]
                path.append(cells[layer])
                path.extend(active if layer == 0 else active[::-1])
                layer = 1 - layer
                path.append(cells[layer])
                if selected:
                    assert i == len(columns) - 1 and len(selected) == 1
                    extra = chains[selected[0]]
                    path.extend(extra if layer == 0 else extra[::-1])
    elif not doubled:
        # All horizontal marks are distinct detours on the axial cycle.
        start = verts[0] if verts else 0
        path = [exposed[start + m], exposed[start]] if verts else []
        for j in range(m):
            i = (start + j) % m
            sector = tet(*poles, i, (i + 1) % m)
            central.add(sector)
            path.append(sector)
            for layer in (0, 1):
                if horizontal(layer, i):
                    path.extend(detour(layer, i, i + 1))
    else:
        anchor = doubled[0]
        # Each layer is a cyclic row. The wrapped edge is the horizontal
        # attachment between the two rim sides incident to the fan anchor.
        sides = [(anchor + i) % m for i in range(m)]
        columns = [pair(anchor, sides[i], sides[i + 1]) for i in range(1, m - 1)]
        rows = []
        for layer in (0, 1):
            row = []
            for j, cells in enumerate(columns):
                row.append(cells[layer])
                i = sides[j + 1]
                if j + 1 < len(columns) and horizontal(layer, i):
                    row.extend(detour(layer, i, i + 1))
            row.extend(detour(layer, anchor - 1, anchor))
            assert all(len(x & y) == 3 for x, y in pairwise(row + row[:1]))
            rows.append(row)
        side = verts[0] if verts else sides[1]
        owners = []
        for layer in (0, 1):
            (owner,) = (
                cells[layer]
                for cells in columns
                if facet(port(layer, side)) <= cells[layer]
            )
            owners.append(rows[layer].index(owner))
        i, j = owners
        path = rows[0][i + 1 :] + rows[0][: i + 1]
        if verts:
            path.extend([exposed[side], exposed[m + side]])
        path += rows[1][j:] + rows[1][:j]

    # Check the independently reconstructed abstract rim triangulation. In
    # either pole view the rim is convex, so noncrossing combinatorial
    # diagonals give the same valid central mesh in every realization.
    if any(tet(*poles) <= t for t in central):
        assert central == {tet(*poles, i, (i + 1) % m) for i in range(m)}
    else:
        top = {t - {poles[0]} for t in central if poles[0] in t}
        bottom = {t - {poles[1]} for t in central if poles[1] in t}
        assert top == bottom and len(top) == m - 2
        incidence = Counter(tuple(sorted(e)) for t in top for e in combinations(t, 2))
        perimeter = {tuple(sorted((i, (i + 1) % m))) for i in range(m)}
        assert {e for e, n in incidence.items() if n == 1} == perimeter
        diagonals = [e for e, n in incidence.items() if n == 2]
        assert len(diagonals) == m - 3
        assert not any(
            a < c < b < d or c < a < d < b
            for (a, b), (c, d) in combinations(diagonals, 2)
        )
    expected = central | set(exposed.values())
    assert len(path) == len(expected) and set(path) == expected
    assert all(len(v) == 4 for v in path) and all(
        len(x & y) == 3 for x, y in pairwise(path)
    )
    return path


def check(orders, filename):
    solver = run_path(str(Path(__file__).with_name("marked-prism.py")))
    for m in orders:
        edges, marks = solver["pattern"](m)
        count = 0
        for ids in marks:
            construct(m, [edges[i] for i in ids])
            count += 1
        print(f"m={m}: verified paths on all {count} labelled matchings")
    m = 9
    edges, _ = solver["pattern"](m)
    marks = [edges[i] for i in (0, 3, 6, 9, 12, 15, 20, 23, 26)]
    path = construct(m, marks)
    if filename:
        filename.write_text(
            json.dumps(
                {
                    "rim_size": m,
                    "poles": [m, m + 1],
                    "matching": marks,
                    "traversal": [sorted(t) for t in path],
                }
            )
            + "\n"
        )
    rng = random.Random(977)
    for m in (12, 24, 51, 90):
        edges, _ = solver["pattern"](m)
        for trial in range(30):
            rng.shuffle(edges)
            used = set()
            marks = []
            for e in edges:
                if not used.intersection(e) and rng.randrange(4):
                    marks.append(e)
                    used.update(e)
            construct(m, marks)
    print("Also checked 120 seeded mixed matchings with rim orders 12, 24, 51 and 90.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "orders",
        nargs="*",
        type=int,
        help="enumerate every labelled prism matching (default: orders 3..8)",
    )
    parser.add_argument(
        "--witness", type=Path, help="write the constructed nonagon path"
    )
    args = parser.parse_args()
    check(args.orders or range(3, 9), args.witness)
