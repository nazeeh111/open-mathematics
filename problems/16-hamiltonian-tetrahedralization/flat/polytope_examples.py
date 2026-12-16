"""Exhaustive comparison for exact hulls with nonsimplicial facets.

For each input and every marking by four triangular facets, enumerate all
boundary triangulations, every oriented filling, and all complementary pairs
of simple paths in the dual. Independently check tetrahedron compatibility,
volume, the maximum cut scores and the predicted pairing.
"""

import sys
from collections import Counter, defaultdict
from functools import cmp_to_key
from itertools import combinations, pairwise, product
from random import Random

from criterion import ROOT, classify
from four import pairings
from geometry import det, facets, outer, sign
from tree_mesh import optimal
from windows import words

from obstruction import fillings

sys.path.insert(0, str(ROOT / "covers"))
from verify import compatible


def polygon_orders(P, F):
    """Use an outside vertex to sort a convex facet around its first corner."""
    a = min(F)
    z = next(v for v in range(len(P)) if v not in F)
    ring = [a] + sorted(set(F) - {a}, key=cmp_to_key(lambda i, j: det(P, a, i, j, z)))

    def visit(L):
        if len(L) < 3:
            yield ()
            return
        for k in range(1, len(L) - 1):
            f = tuple(sorted((L[0], L[k], L[-1])))
            step = (f, -sign(det(P, *f, z)))
            for left in visit(L[: k + 1]):
                for right in visit(L[k:]):
                    yield (step,) + left + right

    yield from visit(ring)


def samples():
    # The supporting quadrilateral in the disjoint-edge example, then
    # the extra arm vertex forming a second quadrilateral.
    P = [(20, 0, 0), (0, 20, 0), (0, 0, 20), (0, 0, 0), (4, 5, 16), (16, -5, 4)]
    yield P
    yield P + [(4, 7, 14)]
    # Two polygonal bases at a hinge.
    for r, s in [(1, 2), (2, 2), (2, 3), (3, 3)]:
        P = [(0, 0, 1000), (0, -100, 0), (0, 100, 0)]
        P.extend(
            (20 + (j + 1) * (r - j), 90 * (r - 1 - 2 * j) // r, 0) for j in range(r)
        )
        for j in range(s):
            t = 20 + (j + 1) * (s - j)
            P.append((-t, 90 * (2 * j + 1 - s) // s, t))
        yield P
    # A fan with a pole in the rim plane (case D).
    yield [(2, 1, 0), (0, 0, 1), (0, 0, 0), (2, 2, 0), (1, 3, 0), (1, 0, 0), (0, 2, 0)]
    # Reproducible integer hulls on a small grid.
    rng = Random(7729)
    for n, trials in ((6, 18), (7, 24), (8, 24)):
        grid = list(product(range(3), repeat=3))
        while trials:
            P = rng.sample(grid, n)
            wall = facets(P)
            if not wall or min(map(len, wall)) < 3 or not 3 < max(map(len, wall)) < n:
                continue
            if any(sum(i in f for f in wall) < 3 for i in range(n)):
                continue
            tri = sorted(f for f in wall if len(f) == 3)
            if len(tri) < 4 or not optimal(P, wall, tri[:4]):
                continue
            trials -= 1
            yield P


def score(tree, marks):
    """Recover each split from the actual dual, without using plane signs."""
    adj = defaultdict(set)
    for c, t in combinations(tree, 2):
        if len(set(c) & set(t)) == 3:
            adj[c].add(t)
            adj[t].add(c)
    assert sum(map(len, adj.values())) == 2 * (len(tree) - 1)
    owners = [next(t for t in tree if set(f) <= set(t)) for f in marks]
    splits = Counter()
    for t in tree:
        for other in adj[t]:
            if other > t:
                continue
            seen = {t}
            todo = {other}
            while todo:
                seen.update(todo)
                todo = set.union(*(adj[c] for c in todo)) - seen
            splits[sum(q in seen - {t} for q in owners)] += 1
    return splits[2], splits[1] + splits[2] + splits[3]


def changed_owner():
    """Changing the first owner on an arm can turn a strict cut flat."""
    P = [
        (-3, 6, 0),
        (0, 0, 6),
        (-6, 0, 0),
        (0, 0, -6),
        (-4, 2, 2),
        (3, 6, 0),
        (6, 0, 0),
    ]
    marks = words("023 035 024 014")
    initial = words("0123 0124 0135 1356")
    p = words("0234")
    q = words("0345 3456 2346 1246 1456 0145")
    assert classify(P, None, marks) is None
    wall = facets(P)
    assert [g for g in wall if len(g) > 3] == [(1, 2, 3, 6)]
    assert det(P, 1, 2, 3, 5) and not det(P, 1, 2, 3, 6)
    assert det(P, 0, 1, 5, 6)
    signs = {t: sign(det(P, *t)) for t in combinations(range(7), 4)}
    reference = tuple(
        sorted(
            (tuple(sorted((marks[0], marks[1]))), tuple(sorted((marks[2], marks[3]))))
        )
    )
    meshes = set()
    switches = 0
    for order in product(*(polygon_orders(P, f) for f in sorted(wall))):
        for mesh in fillings(signs, dict(side for tris in order for side in tris)):
            meshes.add(frozenset(mesh))
            switches += int(any(r != reference for _, r in pairings(mesh, set(marks))))
    assert len(meshes) == 22 and switches == 2
    assert frozenset(initial) in meshes and frozenset(p + q) in meshes
    assert all(compatible(t, u, P) for t, u in combinations(p + q, 2))
    for path, i in [(p, 0), (q, 1)]:
        assert set(marks[i]) <= set(path[0]) and set(marks[i + 2]) <= set(path[-1])
        assert all(len(set(t) & set(u)) == 3 for t, u in pairwise(path))
    print("Changed arm owner: 22 fillings, 2 switched fillings.")


def audit(P):
    n = len(P)
    wall = facets(P)
    tri = sorted(f for f in wall if len(f) == 3)
    assert len(tri) >= 4 and len(wall) > len(tri)
    signs = {c: sign(det(P, *c)) for c in combinations(range(n), 4)}
    choices = defaultdict(set)
    counts = Counter()
    trees = []
    volume = None
    seen = set()
    separated = set()
    for order in product(*(polygon_orders(P, f) for f in sorted(wall))):
        bd = dict(side for mesh in order for side in mesh)
        assert len(bd) == 2 * n - 4
        total = sum(abs(det(P, 0, *f)) for f in bd)
        volume = volume or total
        assert total == volume
        counts["boundaries"] += 1
        for mesh in fillings(signs, bd):
            frozen = frozenset(mesh)
            assert frozen not in seen and len(frozen) == len(mesh)
            seen.add(frozen)
            assert outer(mesh, signs) == bd
            assert sum(abs(det(P, *c)) for c in mesh) == volume
            for u, v in combinations(mesh, 2):
                k = frozenset((u, v))
                if k not in separated:
                    assert compatible(u, v, P)
                    separated.add(k)
            counts["meshes"] += 1
            for marks, achieved in pairings(mesh, set(tri)):
                choices[marks].add(achieved)
            if len(mesh) == n - 3:
                trees.append(mesh)
    assert trees
    counts["trees"] = len(trees)
    for marks in combinations(tri, 4):
        chosen = optimal(P, wall, marks)
        assert frozenset(chosen) in seen
        assert score(chosen, marks) == max(score(t, marks) for t in trees)
        prediction = classify(P, None, marks)
        reached = choices[marks]
        assert reached and ((len(reached) == 1) == bool(prediction)), (
            P,
            marks,
            reached,
            prediction,
        )
        if prediction:
            assert prediction[1] in reached, (P, marks, prediction, reached)
            counts[prediction[0]] += 1
        counts[len(reached)] += 1
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    changed_owner()
    total = Counter()
    for j, points in enumerate(samples(), 1):
        result = audit(points)
        if j <= 7:
            print(j, dict(result), flush=True)
        total.update(result)
    print(j, "inputs", dict(total))
