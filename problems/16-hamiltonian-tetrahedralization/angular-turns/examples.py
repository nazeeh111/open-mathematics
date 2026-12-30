"""Construct and verify exact axis examples, with genuine polygonal facets."""

from itertools import combinations
from fractions import Fraction
from angular import solve, sufficient, index
from functools import lru_cache
from collections import Counter


def geometry(V, q):
    m = len(V) - 1
    x, y = m + 1, m + 2
    rows = [(q * i * i + h, q * i * i - h, i, 1) for i, h in enumerate(V)] + [
        (1, 0, 0, 0),
        (0, 1, 0, 0),
    ]
    den = [a + b + d for a, b, c, d in rows]

    def det3(u, v, w):
        a, b, c = u
        d, e, f = v
        g, h, i = w
        return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)

    @lru_cache(None)
    def D(a, b, c, d):
        if len({a, b, c, d}) < 4:
            return 0
        p, r, s, t = [rows[i] for i in (a, b, c, d)]
        return (
            t[3] * det3(p[:3], r[:3], s[:3])
            - s[3] * det3(p[:3], r[:3], t[:3])
            + r[3] * det3(p[:3], s[:3], t[:3])
            - p[3] * det3(r[:3], s[:3], t[:3])
        )

    n = m + 3
    chords = set()
    facets = set()
    for a, b, c in combinations(range(n), 3):
        vals = [D(a, b, c, i) for i in range(n)]
        if 0 in (min(vals), max(vals)):
            assert max(vals) > min(vals)
            facets.add(tuple(i for i, v in enumerate(vals) if not v))
    for a, b in combinations(range(n), 2):
        if sum(a in F and b in F for F in facets) >= 2:
            chords.add((a, b))
    for i in range(m):
        assert (i, i + 1) in chords and D(i, i + 1, x, y) * D(0, 1, x, y) > 0
    assert (x, y) in chords
    triangles = set()
    for F in facets:
        distinguished = x if x in F else y if y in F else min(F)
        for a, b in combinations(F, 2):
            if distinguished not in (a, b) and (a, b) in chords:
                triangles.add(tuple(sorted((a, b, distinguished))))
    assert len(triangles) == 2 * n - 4 and all(
        v == 2
        for v in Counter(e for t in triangles for e in combinations(t, 2)).values()
    )
    A = []
    B = []
    for t in sorted(triangles):
        if t[-1] > m:
            continue
        assert D(*t, x) * D(*t, y) > 0
        (A if D(*t, x) * D(0, 1, x, y) > 0 else B).append(t)
    for T, p in [(A, x), (B, y)]:
        ns = index(T, m)[2]
        assert [(u, v, p) for u, v in zip(ns, ns[1:])] == sorted(
            t for t in triangles if p in t and t[1] <= m
        )

    def check(cells):
        assert {v for C in cells for v in C} == set(range(n))
        edges = Counter(t for C in cells for t in combinations(C, 3))
        hull = {t for t, d in edges.items() if d == 1}
        # The convex-tile construction may switch diagonals on flat facets.
        assert len(hull) == len(triangles)
        for f in facets:
            local = [t for t in hull if set(t) <= set(f)]
            assert len(local) == len(f) - 2
            rim = Counter(e for t in local for e in combinations(t, 2))
            assert {e for e, d in rim.items() if d == 1} == {
                e for e in chords if set(e) <= set(f)
            }
        assert {0, x, y} <= set(cells[0]) and {m, x, y} <= set(cells[-1])
        assert all(d in (1, 2) for d in edges.values())
        assert all(D(*T) for T in cells)
        assert all(len(set(U) & set(W)) == 3 for U, W in zip(cells, cells[1:]))

        def vol(T):
            return Fraction(abs(D(*T)), den[T[0]] * den[T[1]] * den[T[2]] * den[T[3]])

        total = sum(vol(T) for T in cells)
        assert total == sum(vol((x,) + t) for t in triangles if x not in t)
        for T, U in combinations(cells, 2):
            C = set(T) & set(U)
            left = set(T) - C
            right = set(U) - C
            Z = left | right
            hits = set()
            for R in combinations(Z, 3 - len(C)):
                S = tuple(C) + R
                values = {v: D(*S, v) * (1 if v in left else -1) for v in Z}
                if min(values.values()) >= 0 or max(values.values()) <= 0:
                    hits.update(v for v, u in values.items() if u)
                if hits == Z:
                    break
            assert hits == Z, (T, U)
        return total

    strict = {}
    for t in B:
        for u in B:
            if (u[0], u[2]) not in [(t[0], t[1]), (t[1], t[2])]:
                continue
            labels = tuple(sorted(set(t + u + (y,))))
            coeff = {
                w: (-1) ** i * D(*(labels[:i] + labels[i + 1 :]))
                for i, w in enumerate(labels)
            }
            tips = set(t) ^ set(u)
            if all(coeff[v] * coeff[w] < 0 for v in tips for w in set(labels) - tips):
                strict.setdefault(t[1], set()).add(u[1])
    check.D = D
    check.triangles = triangles
    return tuple(A), tuple(B), sorted(F for F in facets if len(F) > 3), check, strict


if __name__ == "__main__":
    # The ten-site obstruction in Two vertices and path covers,
    # coordinates rescaled so the lower polygon is the first side.
    base = [768, 500, 234, -30, -16, 4, 30, 5, 0, 0]
    V = [i * i - 2 * (10**4 * c + i**3) for i, c in enumerate(base)]
    A, B, F, check, s = geometry(V, 1)
    assert not sufficient(9, A, B) and sufficient(9, A, B, s)
    p, R, J = solve(9, A, B, strict=s)
    assert J == {8: ("exchange", 7)} and len(p) == 23
    print("Ten-site block", J, p, check(p))
    cases = [
        ([-11, -1, -15, -9, -1, -15, 2], {3: ("turn", -1)}),
        ([-18, -6, 12, -20, 16, 9, -6, -17], {1: ("cutA", 1), 6: ("cutA", -1)}),
        ([19, 0, 9, -1, -3, 17, -4, 10, -14, 2], {2: ("cutB", -1), 6: ("cutA", -1)}),
        ([-8, 3, 10, 15, 12, 1, 12, -16, 15, -19], {5: ("cutA", -1)}),
    ]
    for V, expected in cases:
        m = len(V) - 1
        A, B, F, check, s = geometry(V, 1)
        assert sufficient(m, A, B)
        p, R, J = solve(m, A, B)
        assert J == expected
        print(V, A, B, F, J, R, str(check(p)), flush=True)
    assert F == [(2, 3, 4, 5), (3, 4, 6, 10)]
    for broken in (p[:-1], [p[0], p[0]] + p[2:], p[::-1]):
        try:
            check(broken)
        except AssertionError:
            continue
        raise AssertionError("Corrupted traversal accepted")
    print("Checked all local moves and rejected three altered traversals.")
