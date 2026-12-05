"""Certify a 351-vertex simplicial type of optimum parallel depth two over all pulls."""

import argparse
import json
from itertools import combinations, pairwise, permutations
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
barrier = run_path(str(HERE / "stacked-round-barrier.py"))
find_path = barrier["find_path"]


def good_order(order):
    return len(order) == len(set(order)) and all(
        len(a & b) == len(a) - 1 for a, b in pairwise(order)
    )


def traverse_group(order, target, replacements):
    i = order.index(target)
    for subpath in permutations(replacements):
        before = not i or len(order[i - 1] & subpath[0]) == len(target) - 1
        after = (
            i == len(order) - 1 or len(order[i + 1] & subpath[-1]) == len(target) - 1
        )
        if before and after:
            order[i : i + 1] = list(subpath)
            return
    raise AssertionError("failed to preserve an exterior contact")


def stack(faces, face, tip, order=None):
    new = [frozenset((*edge, tip)) for edge in combinations(sorted(face), 2)]
    faces.remove(face)
    faces.update(new)
    if order is not None and face in order:
        traverse_group(order, face, new)


def flip_round(mesh, pairs, facets):
    original = mesh.copy()
    used = set()
    moves = []
    for host, addition in pairs:
        assert {host, addition} <= original and not {host, addition} & used
        used.update((host, addition))
        seam = host & addition
        assert (
            len(seam) == 3
            and seam not in facets
            and all(
                any(set(edge) <= f for f in facets) for edge in combinations(seam, 2)
            )
        )
        axis = host ^ addition
        assert not any(axis <= c for c in original)
        new = [axis | (seam - {i}) for i in sorted(seam)]
        assert not (set(new) & original)
        moves.append((host, addition, new))
    assert len(used) == 8
    mesh.difference_update(used)
    for _, _, new in moves:
        assert not (set(new) & mesh)
        mesh.update(new)
    return moves


def labeled(labels, code):
    return frozenset(labels[int(i)] for i in code)


def build():
    _, patches, _ = barrier["shared"]["build"]()
    boxes = [sorted(p, key=sorted) for p in patches[:3]] + [[frozenset((0, 1, 2))]]
    guards = [*patches[:3], {frozenset((-1,))}]
    seed = set().union(*boxes)
    assert len(set().union(*seed)) == 58 and len(seed) == 112
    assert find_path(boxes, guards, -1) is None
    eligible = {}
    for face in seed:
        order = find_path([[t for t in box if t != face] for box in boxes], guards, -1)
        if order:
            assert good_order(order) and set(order) == seed - {face}
            eligible[face] = order
    assert len(eligible) == 69
    q = 8
    path = find_path(boxes, guards, q)
    assert (
        len(path) == 108
        and good_order(path)
        and set(path) == {f for f in seed if q not in f}
    )
    assert sum(q in f for f in eligible) == 2
    groups = {}
    branches = []
    tip = 58
    for f in sorted(seed, key=sorted):
        part = {f}
        t, s = tip, tip + 1
        tip += 2
        stack(part, f, t, path)
        if q in f:
            b, c = sorted(f - {q})
            a = q
        else:
            a, b, c = sorted(f)
        stack(part, frozenset((a, b, t)), s, path)
        z = None
        if f in eligible:
            z = tip
            third_corner = b if q in f else a
            stack(part, frozenset((t, third_corner, s)), z, path)
            tip += 1
        if q in f:
            branches.append((b, c, t, s, z))
        groups[f] = part
    facets = set().union(*groups.values())
    assert tip == 351 and len(facets) == 698
    assert set().union(*facets) == set(range(351))
    for apex in range(351):
        vulnerable = [
            f
            for f, group in groups.items()
            if not any(apex not in tri and len(f & tri) < 2 for tri in group)
        ]
        assert len(vulnerable) <= 1 and not set(vulnerable) & eligible.keys()
    mesh = {f | {q} for f in facets if q not in f}
    path = [f | {q} for f in path]
    assert len(mesh) == 686 and len(path) == 674 and good_order(path)
    assert len(branches) == 4 and sum(z is not None for b, c, t, s, z in branches) == 2
    patches = []
    omitted = set()
    for b, c, t, s, z in branches:
        seam = frozenset((q, b, c))
        (host,) = (cell for cell in path if seam <= cell)
        (D,) = host - seam
        labels = (q, b, c, D, t, s, z)
        template = ["0124", "0145"] if z is None else ["0124", "0146", "0156", "0456"]
        omitted.update(labeled(labels, code) for code in template)
        patches.append(labels)
    assert omitted == mesh - set(path)
    start = len(mesh)
    schedule = []
    for round_index in range(2):
        pairs = []
        for labels in patches:
            if round_index == 0:
                codes = ("0123", "0124")
            else:
                codes = ("0134", "0145" if labels[6] is None else "0146")
            pairs.append(tuple(labeled(labels, code) for code in codes))
        schedule.append(flip_round(mesh, pairs, facets))

    # Preserve the old two host contacts, also when two hosts are
    # consecutive on the old path. Reversing a template swaps the contacts.
    for labels in patches:
        host = labeled(labels, "0123")
        i = path.index(host)
        codes = (
            ["0135", "0345", "1345", "1234", "0234"]
            if labels[6] is None
            else ["0136", "0156", "0456", "0346", "1346", "1234", "0234"]
        )
        route = [labeled(labels, code) for code in codes]
        assert good_order(route) and set(route) <= mesh
        assert (
            labeled(labels, "013") <= route[0] and labeled(labels, "023") <= route[-1]
        )
        for order in (route, route[::-1]):
            if (not i or len(path[i - 1] & order[0]) == 3) and (
                i + 1 == len(path) or len(path[i + 1] & order[-1]) == 3
            ):
                path[i : i + 1] = order
                break
        else:
            raise AssertionError("local port traversal does not fit the host path")
    assert good_order(path) and set(path) == mesh and len(path) == start + 8
    return q, start, path, schedule, facets


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--json", type=Path, help="write the exact flips and final ordered tetrahedra"
    )
    args = parser.parse_args()
    apex, n, path, schedule, facets = build()
    print(f"351 vertices, 698 facets; chosen apex {apex}.")
    print(
        f"All apices exclude one round; {n}-cell pull reaches a {len(path)}-cell path in two rounds of four flips."
    )
    if args.json:
        args.json.write_text(
            json.dumps(
                {
                    "facets": sorted(sorted(f) for f in facets),
                    "apex": apex,
                    "rounds": [
                        [
                            {
                                "old": [sorted(x), sorted(y)],
                                "new": [sorted(t) for t in new],
                            }
                            for x, y, new in moves
                        ]
                        for moves in schedule
                    ],
                    "path": [sorted(t) for t in path],
                }
            )
            + "\n"
        )
