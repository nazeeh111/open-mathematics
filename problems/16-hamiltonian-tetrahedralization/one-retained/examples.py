"""Integer certificates for retaining and releasing a single cone cell."""

import json
import sys
from collections import defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations, pairwise

from routes import DISK, GAPS, connect, routes, sequence, sorted_tuple
from surface import integer_sites, sphere, supporting_graph


def plane(a, b, c):
    x, y, z = (u - v for u, v in zip(b, a))
    p, q, r = (u - v for u, v in zip(c, a))
    i, j, k = y * r - z * q, z * p - x * r, x * q - y * p
    return i, j, k, -i * a[0] - j * a[1] - k * a[2]


def test_hull(points, faces):
    assert len(points) == len(set(points))
    assert set().union(*faces) == set(range(len(points)))
    assert len(faces) == 2 * len(points) - 4

    @cache
    def det(a, b, c, d):
        i, j, k, h = plane(points[a], points[b], points[c])
        x, y, z = points[d]
        return i * x + j * y + k * z + h

    # Strict supporting triangles already reach the Euler bound.
    volume = 0
    for t in faces:
        a, b, c, d = plane(*(points[j] for j in t))
        vals = [
            a * x + b * y + c * z + d
            for i, (x, y, z) in enumerate(points)
            if i not in t
        ]
        assert min(vals) > 0 or max(vals) < 0
        volume += d if vals[0] > 0 else -d
    assert volume == sum(abs(det(0, *t)) for t in faces[:-5]) > 0
    return det, volume


def free(faces, det, i, j):
    a, b = sorted(set(faces[i]) & set(faces[j]))
    (c,) = set(faces[i]) - {a, b}
    (d,) = set(faces[j]) - {a, b}
    assert det(0, a, b, c) * det(0, a, b, d) < 0
    signs = [det(c, d, u, v) for u, v in [(0, a), (a, b), (b, 0)]]
    if min(signs) > 0 or max(signs) < 0:
        return a, b, c, d
    return None


def choose_gap(faces, det, lift):
    for omitted in GAPS:
        for donor, t in enumerate(DISK):
            if len(set(t) & set(DISK[omitted])) == 2 and free(
                faces, det, lift[donor], lift[omitted]
            ):
                return donor, omitted
    raise AssertionError("No available side at the indicated star")


def assemble(k, faces, modules, det, mode):
    choices = sequence(k, "release" if mode.startswith("release") else mode)
    assert len(choices) == len(modules)
    replacements = {}
    traces = []

    def cut(j):
        return [3 * j, 3 * j + 1, 3 * j + 2]

    for j, (word, mapping) in enumerate(zip(choices, modules)):
        gap = None
        if word in ("1324", "1325"):
            donor, gap = choose_gap(faces, det, mapping)
            replacements[mapping[donor]] = mapping[gap]
        visits = routes(word, gap)
        walks = {pair: [mapping[t] for t in path] for pair, path in visits.items()}
        traces.append((cut(j) + cut(j + 1), walks))

    n = len(modules)
    goal = [2, 3 * n + 2]
    if mode == "initial":
        # M_0 ends at S_0. P_0 and P_(m-1) join the two upper contacts.
        goal = [2, 3 * n + 3]
        traces.append(([1, goal[1]], {"01": [1]}))
        traces.append(([0, 3 * n], {"01": [0, 2]}))
    elif mode == "retain":
        # S_0, P_0, P_(m-1) connect the middle left and upper right.
        traces.append(([1, 3 * n], {"01": [1, 0, 2]}))
    else:
        donor = 0 if mode == "release-left" else modules[-1]["P", 1]
        assert free(faces, det, donor, 2)
        replacements[donor] = 2
        traces.append(([1, 0], {"01": [1, 0]}))
    tag, paths = connect(goal, *traces)
    assert tag == "01" and len(replacements) == {"initial": 0, "retain": k}.get(mode, 1)
    order = paths["01"]
    assert len(set(order)) == len(order)
    assert set(order) == set(range(len(faces) - 5)) - set(replacements.values())
    assert set(replacements) <= set(order)
    cells = []
    for pos, i in enumerate(order):
        if i not in replacements:
            cells.append((0, *faces[i]))
            continue
        a, b, c, d = free(faces, det, i, replacements[i])
        before = faces[order[pos - 1]] if pos else faces[-5]
        after = faces[order[pos + 1]] if pos + 1 < len(order) else faces[-1]
        if a not in before:
            a, b = b, a
        assert {a, c} <= set(before) and {b, c} <= set(after)
        cells.extend(((0, a, c, d), (a, b, c, d), (0, b, c, d)))
    return list(map(sorted_tuple, cells)), sorted(replacements.items())


def verify(faces, det, whole, cells, moves, mode):
    old = {sorted_tuple((0, *f)) for f in faces[:-5]}
    removed = old - set(cells)
    assert len(cells) == len(set(cells))
    if mode == "release-star":
        assert removed == {t for t in old if 6 in t}
    else:
        assert len(removed) == 2 * len(moves)
        assert removed == {sorted_tuple((0, *faces[j])) for pair in moves for j in pair}
    assert (sorted_tuple((0, *faces[2])) in cells) == (not mode.startswith("release"))
    assert set().union(*cells) == set().union(*faces)
    volumes = [abs(det(*t)) for t in cells]
    assert min(volumes) > 0 and sum(volumes) == whole
    owners = defaultdict(list)
    for cell in cells:
        for f in combinations(cell, 3):
            (a,) = set(cell) - set(f)
            owners[f].append(a)
    assert {f for f, tips in owners.items() if len(tips) == 1} == set(
        map(sorted_tuple, faces)
    )
    for f, tips in owners.items():
        if len(tips) != 1:
            a, b = tips
            assert det(*f, a) * det(*f, b) < 0
    assert set(faces[-5]) < set(cells[0]) and set(
        faces[-4 if mode == "initial" else -1]
    ) < set(cells[-1])
    for left, right in pairwise(cells):
        common = sorted_tuple(set(left) & set(right))
        assert len(common) == 3 and len(owners[common]) == 2
    return {"flips": moves, "traversal": cells, "minimum": min(volumes)}


def example(k):
    faces, rim, modules, slots = sphere(k)
    supporting_graph(faces)
    pts = integer_sites(k, faces, rim)
    det, volume = test_hull(pts, faces)
    out = {
        "k": k,
        "vertices": pts,
        "faces": faces,
        "contacts": faces[-5:],
        "fixed": sorted_tuple((0, *faces[2])),
        "sixfold_volume": volume,
        "openings": slots,
    }
    for key in ("initial", "retain", "release-left", "release-right"):
        cells, moves = assemble(k, faces, modules, det, key)
        out[key] = verify(faces, det, volume, cells, moves, key)
    a, b = (out[z]["flips"][0] for z in ("release-left", "release-right"))
    assert set(a) & set(b) == {2}
    return out


def encode(payload):
    return json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n"


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    if sys.argv[1:]:
        assert len(sys.argv) == 3 and sys.argv[1] == "--json"
        print(encode(example(int(sys.argv[2]))), end="")
        return
    for k in (1, 2, 3):
        result = example(k)
        print(
            "k",
            k,
            "vertices",
            len(result["vertices"]),
            "facets",
            len(result["faces"]),
            "sixfold volume",
            result["sixfold_volume"],
        )
        for key in ("initial", "retain", "release-left", "release-right"):
            rec = result[key]
            print(
                key,
                "flips",
                rec["flips"],
                "cells",
                len(rec["traversal"]),
                "minimum",
                rec["minimum"],
            )
        print("JSON SHA-256", sha256(encode(result).encode()).hexdigest(), flush=True)


if __name__ == "__main__":
    main()
