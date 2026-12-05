"""Replay a logarithmic-depth flip schedule for the q-pull of a three-armed stack.

The two unchanged arms are included combinatorially. The modified arm and
central tetrahedron use exact moment-curve coordinates for every circuit.
See parallel-arm-upper.md for the proof in arbitrary general position.
"""

import argparse
from collections import defaultdict
from itertools import combinations, pairwise
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
orient = run_path(str(ROOT / "obstruction/enumerate.py"))["orient"]
a, b = 0, 1


def cell(*labels):
    return frozenset(labels)


def circuit(points, labels):
    ordered = sorted(labels)
    assert len(ordered) == 5
    signs = [
        (-1) ** j * orient(*(points[v] for v in ordered[:j] + ordered[j + 1 :]))
        for j in range(5)
    ]
    assert all(signs)
    return {
        frozenset(cell(*ordered) - {v} for v, s in zip(ordered, signs) if s > 0),
        frozenset(cell(*ordered) - {v} for v, s in zip(ordered, signs) if s < 0),
    }


def apply_round(mesh, changes, points):
    old, new = set(), set()
    for before, after in changes:
        assert len(before & after) == 0
        assert sorted((len(before), len(after))) == [2, 3]
        assert {frozenset(before), frozenset(after)} == circuit(
            points, set().union(*before)
        )
        assert before <= mesh and not (after & mesh)
        assert not (old & before) and not (new & after)
        old.update(before)
        new.update(after)
    return (mesh - old) | new


def arm(apex, second, first, new_vertices):
    path = [first, *new_vertices]
    return [cell(apex, second, x, y) for x, y in pairwise(path)]


def run(m):
    assert m >= 1
    n = m + 1
    k = (n - 1).bit_length()
    rim = [3, 2, *range(4, 4 + m)]
    points = {v: (t, t * t, t * t * t) for t, v in enumerate([a, *rim, b])}
    # On the two unchanged arms, the first cells own 023 and 031.
    left = arm(a, 2, 3, range(4 + m, 4 + 2 * m))
    right = arm(a, 3, 1, range(4 + 2 * m, 4 + 3 * m))
    intervals = list(pairwise(rim))
    mesh = set(left + right + [cell(a, b, x, y) for x, y in intervals])
    assert len(mesh) == 3 * m + 1
    triangles = set()
    merge_rounds = 0
    while len(intervals) > 1:
        next_intervals = []
        changes = []
        for first, second in zip(intervals[::2], intervals[1::2]):
            x, y = first
            mid, z = second
            assert y == mid
            base = cell(x, y, z)
            changes.append(
                (
                    {cell(a, b, x, y), cell(a, b, y, z)},
                    {cell(a, b, x, z), base | {a}, base | {b}},
                )
            )
            triangles.add(base)
            next_intervals.append((x, z))
        if len(intervals) % 2:
            next_intervals.append(intervals[-1])
        mesh = apply_round(mesh, changes, points)
        intervals = next_intervals
        merge_rounds += 1
    assert merge_rounds == k and len(triangles) == m
    anchor = rim[0]
    expansions = 0
    while any(anchor not in t for t in triangles):
        owners = defaultdict(list)
        for t in triangles:
            for e in combinations(t, 2):
                owners[frozenset(e)].append(t)
        first_round, second_round = [], []
        used, added = set(), set()
        for t in triangles:
            if anchor not in t:
                continue
            diagonal = t - {anchor}
            adjacent = owners[diagonal]
            if len(adjacent) == 1:
                continue
            (far,) = set(adjacent) - {t}
            assert anchor not in far and not (set(adjacent) & used)
            used.update(adjacent)
            (w,) = far - diagonal
            switched = [cell(anchor, w, r) for r in diagonal]
            added.update(switched)
            middle = cell(anchor, w, *diagonal)
            # The old-to-new two-cell side is strict at exactly one pole.
            options = []
            for p, q in ((a, b), (b, a)):
                before = {tri | {p} for tri in adjacent}
                after = {middle, *(tri | {p} for tri in switched)}
                if frozenset(before) in circuit(points, middle | {p}):
                    options.append(
                        (
                            (before, after),
                            (
                                {middle, *(tri | {q} for tri in adjacent)},
                                {tri | {q} for tri in switched},
                            ),
                        )
                    )
            ((forward, backward),) = options
            first_round.append(forward)
            second_round.append(backward)
        assert used and len(added) == len(used)
        mesh = apply_round(mesh, first_round, points)
        mesh = apply_round(mesh, second_round, points)
        triangles = (triangles - used) | added
        expansions += 1
    assert expansions <= k - 1

    path = list(reversed(left))
    pole, other = a, b
    for x, y in pairwise(rim[1:]):
        path.extend([cell(pole, anchor, x, y), cell(other, anchor, x, y)])
        pole, other = other, pole
    path.append(cell(a, b, rim[0], rim[-1]))
    path.extend(right)
    assert cell(0, 2, 3) <= path[m] and cell(0, 3, 1) <= path[-m - 1]
    assert len(path) == len(mesh) == 4 * m + 1 and set(path) == mesh
    assert all(len(x & y) == 3 for x, y in pairwise(path))
    return merge_rounds, expansions


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument(
        "m", type=int, nargs="*", help="arm lengths (default: 1 through 48)"
    )
    args = parser.parse_args()
    for m in args.m or range(1, 49):
        merges, expansions = run(m)
        print(
            f"m={m}: {merges} merge rounds + {2 * expansions} layer-switch rounds; {4 * m + 1} path cells"
        )
