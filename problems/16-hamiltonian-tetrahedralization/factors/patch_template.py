"""Find or verify a two-crossing path template on the four-sector hull."""

import argparse
import json
import sys
from itertools import combinations, pairwise
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "gluing"))
from family import build


def sector(j):
    a, b = 2 + j, 2 + (j + 1) % 4
    v, w = 6 + 2 * j, 7 + 2 * j
    return [frozenset(t) for t in ((0, a, v), (0, b, v), (1, a, b), (a, v, w))]


def fixture(original, apex, repaired):
    seam = sector(repaired)[3]
    private = set(range(14 + 18 * repaired, 32 + 18 * repaired))
    patch = {f for f in original if f & private}
    assert len(patch) == 37
    return sorted((f for f in (original - patch) | {seam} if apex not in f), key=sorted)


def links(faces):
    return [
        (i, j)
        for i, j in combinations(range(len(faces)), 2)
        if len(faces[i] & faces[j]) == 2
    ]


def bridge(faces, j):
    a, _, lo, _ = sector(j)
    _, b, lp, _ = sector((j - 1) % 4)
    return [
        tuple(sorted((faces.index(u), faces.index(v)))) for u, v in ((a, b), (lo, lp))
    ]


def find(faces, apex, repaired, boundary, timeout):
    import z3

    es = links(faces)
    xs = [z3.Bool(f"e{i}") for i in range(len(es))]
    s = z3.SolverFor("QF_FD")
    s.set(timeout=timeout)
    incidence = [[] for _ in faces]
    for (i, j), x in zip(es, xs):
        incidence[i].append(x)
        incidence[j].append(x)
    for i, f in enumerate(faces):
        end = z3.Bool(f"p{i}")
        if not any(
            f & set(range(14 + 18 * k, 32 + 18 * k))
            for k in range(1, 4)
            if k != repaired
        ):
            s.add(z3.Not(end))
        s.add(z3.PbEq([(x, 1) for x in [*incidence[i], end]], 2))
    for k in range(1, 4):
        if k != repaired:
            group = set(range(14 + 18 * k, 32 + 18 * k))
            s.add(
                z3.PbEq(
                    [(z3.Bool(f"p{i}"), 1) for i, f in enumerate(faces) if f & group], 1
                )
            )
    for pair in bridge(faces, boundary):
        s.add(xs[es.index(pair)])
    while s.check() == z3.sat:
        graph = [[] for f in faces]
        model = s.model()
        for (i, j), x in zip(es, xs):
            if z3.is_true(model[x]):
                graph[i].append(j)
                graph[j].append(i)
        i = next(i for i, row in enumerate(graph) if len(row) == 1)
        path = [i]
        seen = {i}
        while tail := set(graph[i]) - seen:
            (i,) = tail
            path.append(i)
            seen.add(i)
        if len(path) == len(faces):
            return {
                "apex": apex,
                "repaired": repaired,
                "boundary": boundary,
                "path": [sorted(faces[i]) for i in path],
            }
        unseen = set(range(len(faces))) - seen
        while unseen:
            todo = [next(iter(unseen))]
            part = set(todo)
            for i in todo:
                for j in graph[i]:
                    if j not in part:
                        part.add(j)
                        todo.append(j)
            unseen -= part
            s.add(
                z3.Or(*[x for (i, j), x in zip(es, xs) if (i in part) != (j in part)])
            )


def verify(original, d):
    fs = fixture(original, d["apex"], d["repaired"])
    path = [frozenset(row) for row in d["path"]]
    assert len(path) == len(fs) and set(path) == set(fs)
    assert all(len(a & b) == 2 for a, b in pairwise(path))
    edges = {tuple(sorted((fs.index(a), fs.index(b)))) for a, b in pairwise(path)}
    assert set(bridge(fs, d["boundary"])) <= edges
    assert sector(d["repaired"])[3] in path[1:-1]
    for k in range(1, 4):
        if k != d["repaired"]:
            labels = set(range(14 + 18 * k, 32 + 18 * k))
            assert sum(bool(f & labels) for f in [path[0], path[-1]]) == 1


def model(k):
    # Each sector in order has the same two shared ring corners and twenty
    # private labels (two stacking vertices followed by eighteen patch labels).
    def labels(j):
        return [
            0,
            1,
            2 + j,
            2 + (j + 1) % k,
            2 + k + 2 * j,
            3 + k + 2 * j,
            *range(3 * k + 2 + 18 * j, 3 * k + 20 + 18 * j),
        ]

    return [labels(j) for j in range(k)]


def replicate(template, k):
    if k < 4:
        raise ValueError("at least four sectors required")
    assert template["repaired"] == 1 and template["boundary"] == 2
    old, new = model(4), model(k)

    def map_face(face):
        (j,) = [j for j in range(4) if face <= set(old[j])]
        dest = j if j < 2 else j + k - 4
        translate = dict(zip(old[j], new[dest]))
        return frozenset(translate[v] for v in face)

    old_path = list(map(frozenset, template["path"]))
    path = []
    for i, t in enumerate(old_path):
        if i:
            prev = old_path[i - 1]
            A, _, bottom, _ = sector(2)
            _, B, bottom_prev, _ = sector(1)
            top_join = {prev, t} == {A, B}
            bottom_join = {prev, t} == {bottom, bottom_prev}
            if top_join or bottom_join:
                middle = []
                for row in new[2 : k - 2]:
                    a, b, v, w = row[2:6]
                    if top_join:
                        middle.extend(
                            map(
                                frozenset,
                                [(0, a, v), (a, v, w), (a, b, w), (b, v, w), (0, b, v)],
                            )
                        )
                    else:
                        middle.append(frozenset([1, a, b]))
                path.extend(middle if prev in (B, bottom_prev) else reversed(middle))
        path.append(map_face(t))
    hull, _ = build(k)
    apex = new[0][old[0].index(template["apex"])]
    desired = {f for f in hull if apex not in f}
    for j in range(1, k - 2):
        row = new[j]
        private = set(row[6:])
        patch = {f for f in desired if f & private}
        assert len(patch) == 37
        desired -= patch
        desired.add(frozenset((row[2], row[4], row[5])))
    assert len(path) == len(desired) and set(path) == desired
    assert all(len(a & b) == 2 for a, b in pairwise(path))
    return path


def expand(k, template, path, points):
    from midpoint_flip import PROBLEM, certify_patch, check, orient
    from patch_family import sector as patch_sector

    hull, _ = build(k)
    canonical = json.loads((PROBLEM / "hard-instance/polytope.json").read_text())
    reference = list(map(frozenset, canonical["facets"]))
    certificates = certify_patch(reference)
    rows = model(k)
    apex = rows[0][model(4)[0].index(template["apex"])]
    caps = {
        frozenset((r[2], r[4], r[5])): j for j, r in enumerate(rows) if 1 <= j < k - 2
    }
    pole = frozenset([apex])
    original = {f | pole for f in hull if apex not in f}
    expected = set(original)
    cells = []
    for i, f in enumerate(path):
        if f not in caps:
            cells.append(f | pole)
            continue
        region = patch_sector(reference, k, caps[f])[:37]
        ports = [
            next(j + 45 for j, tri in enumerate(region) if len(tri & outside) == 2)
            for outside in (path[i - 1], path[i + 1])
        ]
        paths, options = certificates[tuple(sorted(ports))]
        for leaf, host in options.values():
            route = paths[leaf]
            if route[0] != ports[0]:
                route = route[::-1]
            assert route[0] == ports[0] and route[-1] == ports[1]
            at = route.index(host)
            a, b = region[host - 45], region[leaf - 45]
            side = a & b
            (p,) = a - b
            (q,) = b - a
            (x,) = side & region[route[at - 1] - 45]
            (y,) = side & region[route[at + 1] - 45]
            assert x != y
            signs = [
                orient(points[p], points[q], points[u], points[v])
                for u, v in ((apex, x), (x, y), (y, apex))
            ]
            if min(signs) <= 0 <= max(signs):
                continue
            new = [
                frozenset(t) for t in ((apex, p, q, x), (p, q, x, y), (apex, p, q, y))
            ]
            expected.difference_update((a | pole, b | pole))
            expected.update(new)
            cells.extend(
                [region[t - 45] | pole for t in route[:at]]
                + new
                + [region[t - 45] | pole for t in route[at + 1 :]]
            )
            break
        else:
            raise ValueError("no strict patch repair")
    assert len(cells) == len(set(cells)) and set(cells) == expected
    assert len(cells) == len(original) + k - 3
    return check(points, list(map(sorted, hull)), list(map(sorted, cells)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--find", action="store_true")
    parser.add_argument("--sectors", type=int, default=4)
    parser.add_argument(
        "--realization", type=Path, help="integer hull JSON from weight_family.py"
    )
    args = parser.parse_args()
    orig, _ = build(4)
    target = HERE / "patch-template.json"
    if args.find:
        v, repaired, boundary = 18, 1, 2
        fs = fixture(orig, v, repaired)
        d = find(fs, v, repaired, boundary, 30000)
        if d is None:
            raise ValueError("no witness found in budget")
        verify(orig, d)
        target.write_text(json.dumps(d, separators=(",", ":")) + "\n")
        print(v, repaired, boundary, len(d["path"]))
        return
    d = json.loads(target.read_text())
    verify(orig, d)
    path = replicate(d, args.sectors)
    if args.realization:
        points = json.loads(args.realization.read_text())["vertices"]
        assert len(points) == 21 * args.sectors + 2
        print(json.dumps(expand(args.sectors, d, path, points)))
    print("Sectors", args.sectors, "facets after patch contraction", len(path))
    print("Initial template:", len(d["path"]), "facets at four-sector apex", d["apex"])


if __name__ == "__main__":
    main()
