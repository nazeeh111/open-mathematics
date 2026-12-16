"""Read the explicit integer instance without importing the constructor.

Recover the triangulated boundary from the submitted tetrahedra. Verify
supporting planes, combinatorics, disjoint flip circuits and all three
cycles, including the two overlapping cycles before the changes.
"""
from collections import Counter, defaultdict
from itertools import combinations
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def check(file):
    data = json.loads(Path(file).read_text())
    X = data["vertices"]
    k = data["k"]
    assert type(k) is int and k >= 4 and k % 2 == 0
    n = len(X)
    assert n == 123*k//2 + 2
    assert all(len(row) == 3 and all(type(q) is int for q in row) for row in X)
    assert len(set(map(tuple, X))) == n

    def values(f):
        i, j, l = f
        a, b, c = X[i]
        x, y, z = X[j]
        u, v, w = X[l]
        r = (y-b)*(w-c) - (z-c)*(v-b)
        s = (z-c)*(u-a) - (x-a)*(w-c)
        t = (x-a)*(v-b) - (y-b)*(u-a)
        return r, s, t, r*a + s*b + t*c

    def side(f, i):
        u, v, w, d = values(f)
        a, b, c = X[i]
        return u*a + v*b + w*c - d

    def cells(rows, cyclic):
        result = [frozenset(t) for t in rows]
        assert len(set(result)) == len(result)
        assert all(len(s) == 4 and sorted(s) == t and min(s) >= 0 and max(s) < n
                   for t, s in zip(rows, result))
        if cyclic:
            assert len(result) >= 3
            assert all(len(a & b) == 3 for a, b in zip(result, result[1:]+result[:1]))
        return result

    final = cells(data["cycle"], True)
    assert len(final) == 126*k - 6
    owners = defaultdict(list)
    volume = 0
    for t in final:
        for v in t:
            a = side(sorted(t-{v}), v)
            assert a
            owners[t-{v}].append(a)
        volume += abs(a)
    boundary = set()
    for f, tips in owners.items():
        if len(tips) == 2:
            assert min(tips) < 0 < max(tips)
            continue
        assert len(tips) == 1
        boundary.add(f)
        u, v, w, d = values(sorted(f))
        if tips[0] < 0:
            u, v, w, d = -u, -v, -w, -d
        for j, (a, b, c) in enumerate(X):
            if j not in f:
                assert u*a + v*b + w*c > d
    assert len(boundary) == 2*n-4 and set.union(set(), *boundary) == set(range(n))
    p = data["apex"]
    assert 0 <= p < n and sum(abs(side(f, p)) for f in boundary) == volume

    # A simple triangulated sphere with all triangles facial and a
    # diagonal in every four-cycle has no separating triangle or square.
    adj = defaultdict(set)
    for f in boundary:
        for v in f:
            adj[v].update(f-{v})
    assert 5 == min(map(len, adj.values())) and max(map(len, adj.values())) <= 16
    for a, row in adj.items():
        for b in row:
            for c in row & adj[b]:
                assert frozenset((a, b, c)) in boundary
        for b, c in combinations(row, 2):
            if c not in adj[b]:
                assert (adj[b] & adj[c]) - {a} <= row

    # Check the assumptions of the black-corner count directly on
    # the recovered boundary, without using a prism labeling.
    patch = json.loads((HERE / "patch.json").read_text())
    faces = [v for i, v in enumerate(patch["faces"]) if i not in patch["removed"]]
    all_faces = Counter()
    occurrences, black, sides, private = Counter(), Counter(), Counter(), set()
    assert len(data["patches"]) == 3*k
    for m in data["patches"]:
        assert len(m) == len(set(m)) == 24
        local = {m[j] for j in range(24) if j not in patch["rim"]}
        assert not local & private
        private.update(local)
        r = [m[j] for j in patch["rim"]]
        sides.update(frozenset((s, t)) for s, t in zip(r, r[1:]+r[:1]))
        occurrences.update(m)
        black.update((m[22], m[4]))
        all_faces.update(frozenset(m[v] for v in f) for f in faces)
    assert all_faces == Counter(boundary)
    assert len(black) == 2*k and set(black.values()) == {3}
    assert max(occurrences.values()) <= 4 and all(occurrences[v] == 1 for v in private)
    assert set(sides.values()) == {2}
    assert all(len(z & black.keys()) <= 1 for z in sides)
    assert all(occurrences[v] == black[v] for v in black)

    cone = {f | {p} for f in boundary if p not in f}
    assert len(cone) == 123*k - 5
    assert len(data["overlap"]) == 2
    x, y = (set(cells(row, True)) for row in data["overlap"])
    assert x | y == cone
    assert len(x) == len(y) == 120*k - 4
    # Establish each strict flip independently by its five-point circuit.
    removed, added = set(), set()
    for row in data["flips"]:
        a, b = cells(row, False)
        assert {a, b} <= cone and not {a, b} & removed
        F = a & b
        assert len(F) == 3
        removed.update((a, b))
        points = sorted(a | b)
        coeff = [(-1)**j * side([w for w in points if w != v][:3],
                                [w for w in points if w != v][-1])
                 for j, v in enumerate(points)]
        assert sum(coeff) == 0 and all(coeff)
        assert frozenset(F) in {frozenset(v for v, d in zip(points, coeff) if d*s > 0)
                                for s in (-1, 1)}
        triple = {frozenset(points)-{v} for v in F}
        assert not (added & triple or triple & cone)
        added.update(triple)
    assert len(removed) == 2*(3*k-1) and (cone-removed) | added == set(final)
    print(f"k={k}, {n} vertices, {len(boundary)} strict triangular facets, "
          f"maximum degree {max(map(len, adj.values()))}")
    print(f"Every cone requires at least {max(1, (k+5)//6-2)} disjoint paths by the count")
    print(f"Two overlapping cycles of {len(x)} cells cover the {len(cone)} cells at {p}")
    print(f"{len(removed)//2} disjoint strict flips, Hamiltonian cycle of {len(final)} cells")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    check(sys.argv[1] if len(sys.argv) > 1 else HERE / "k26.json")
