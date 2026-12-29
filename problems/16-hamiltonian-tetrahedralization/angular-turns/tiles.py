"""Convex pieces in central projection from x. No floating point arithmetic."""

from itertools import combinations
from collections import Counter


def tile_data(triangles, x, D):
    T = list(triangles)
    U = sorted({u for t in T for u in t})
    assert len(T) == len(U) - 2
    # The order must give the boundary of a polygon and all other edges
    # are interior diagonals. These pieces lie in a given polygon forest.
    E = Counter(e for t in T for e in combinations(t, 2))
    assert max(E.values()) <= 2
    rim = {e for e, c in E.items() if c == 1}
    assert rim == set(zip(U, U[1:])) | {(U[0], U[-1])}
    signs = {D(x, *t) > 0 for t in combinations(U, 3)}
    assert len(signs) == 1 and all(D(x, *t) for t in combinations(U, 3))
    choices = {i for i in U if (i - 1, i) in rim and (i, i + 1) in rim}
    assert any(i + 1 in choices for i in choices)
    return choices


def fill(triangles, x, used, D):
    """Order all cells of a convex piece between the two sides at a free pivot."""
    T = list(triangles)
    free = tile_data(T, x, D) - used
    i = max(free, key=lambda v: (sum(v in t for t in T), -v))
    entry = {x, i - 1, i}
    exit_face = {x, i, i + 1}
    pending = set(T)
    path = []
    face = entry
    while face != exit_face:
        (t,) = [t for t in pending if face - {x} <= set(t)]
        pending.remove(t)
        path.append(t + (x,))
        (j,) = set(t) - face
        face = {x, i, j}
    assert all(i not in t for t in pending)
    active = [e for e in (tuple(v for v in C if v not in (x, i)) for C in path)]
    while pending:
        e = active.pop()
        matches = [t for t in pending if set(e) <= set(t)]
        if not matches:
            continue
        (t,) = matches
        pending.remove(t)
        active.extend(f for f in combinations(t, 2) if f != e)
        seam = set(e) | {x}
        (p,) = [p for p, C in enumerate(path) if seam <= set(C)]
        C = path[p]
        reach = (set(path[p - 1]) & set(C)) if p else entry
        leave = (set(path[p + 1]) & set(C)) if p + 1 < len(path) else exit_face
        assert len(reach) == len(leave) == 3 and reach != leave
        a, b = e
        (r,) = set(C) - seam
        (s,) = set(t) - seam
        fresh = [tuple(sorted((r, s, x, v))) for v in e]
        if D(a, b, r, s):
            fresh.append(tuple(sorted((a, b, r, s))))
        assert all(D(*X) for X in fresh)
        (start,) = [X for X in fresh if reach <= set(X)]
        (end,) = [X for X in fresh if leave <= set(X)]
        assert start != end
        path[p : p + 1] = [start] + [u for u in fresh if u not in (start, end)] + [end]
    return i, path


def run(V, q, parts):
    from angular import solve
    from examples import geometry

    A, B, F, check, s = geometry(V, q)
    m = len(V) - 1
    D = check.D
    if parts is None:
        from angular import index

        rim = index(A, m)[2]
        parts = [
            [t for t in A if l <= t[0] and t[-1] <= r]
            for l, r in zip(rim, rim[1:])
            if r - l >= 3
        ]
    assert parts
    p, R, J = solve(m, A, B, tiles=parts, D=D)
    six = check(p)
    changed = check.triangles - set(
        e for e in {t for c in p for t in combinations(c, 3)}
    )
    h = sum(max(t) <= m for t in p)
    return A, B, F, J, parts, h, len(changed), len(p), str(six)


if __name__ == "__main__":
    # Distinct strict and flat local replacements, then a simultaneous transfer.
    tests = [
        ([-10, -29, -23, -2, 35, -18, -25], (1, 0, 15)),
        ([-10, -29, -23, 8, 42, -18, -25], (0, 2, 14)),
        ([1, 10, 3, 18, -29, -19, -1, 32, -14, -5, -32], (1, 0, 23)),
    ]
    for V, expected in tests:
        A, B, F, J, parts, h, k, n, vol = run(V, 1, None)
        assert (h, k, n) == expected
        print(
            "sites",
            len(V),
            "actions",
            J,
            "larger facets",
            F,
            "extra cells",
            h,
            "changed boundary triangles",
            k,
            "total cells",
            n,
            "normalized volume",
            vol,
        )

    # One angular interval, partitioned into three convex pieces. Each
    # has an arc of three unit sides and therefore supplies a free slot.
    V = [100 * i * i - i**3 for i in range(11)]
    T = [(0, i, i + 1) for i in range(1, 10)]
    A, B, F, J, parts, h, k, n, vol = run(V, 1, [T[:3], T[3:6], T[6:]])
    assert n == 22 and h == 3 and not k
    print("Three pieces", parts, "cells", n, "normalized volume", vol)
