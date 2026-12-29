"""Check the stronger grid bound directly on arrays with missing points."""

from itertools import pairwise, product


def groups(data):
    """Maximal equal runs, using exclusive right ends."""
    start = 0
    for t in range(1, len(data) + 1):
        if t == len(data) or data[t] != data[start]:
            yield start, t, data[start]
            start = t


def paths(A, stats):
    ans = {}
    next_id = 0
    for t in sorted({x for col in A for x in col if x is not None}):
        for i, col in enumerate(A):
            for j, (x, y) in enumerate(pairwise(col)):
                lower = x is not None and x >= t
                upper = y is not None and y >= t
                if lower == upper:
                    continue
                d = 1 if lower else -1
                dirty = i and any(
                    A[l][q] is None
                    for l in (i - 1, i)
                    for q in range(max(0, j - 1), min(len(col), j + 3))
                )
                if i == 0 or dirty:
                    next_id += 1
                    idx = next_id
                else:
                    candidates = [
                        ans[i - 1, r, t, d]
                        for r in (j, j - d)
                        if (i - 1, r, t, d) in ans
                    ]
                    assert len(candidates) <= 1
                    if candidates:
                        idx = candidates[0]
                    else:
                        next_id += 1
                        idx = next_id
                        assert (d == 1 and j == 0) or (d == -1 and j == len(col) - 2)
                ans[i, j, t, d] = idx
    seen = set()
    for (i, _, _, _), v in ans.items():
        assert (i, v) not in seen
        seen.add((i, v))
    stats["paths"] += next_id
    return ans


def dirty(A):
    return {
        (i + di, j + dj)
        for i, c in enumerate(A)
        for j, x in enumerate(c)
        if x is None
        for di, dj in product(range(-2, 3), repeat=2)
    }


def jumps(A, B, p, q, stats):
    charged = set()
    excluded = dirty(A)
    for i, (old, new) in enumerate(pairwise(A)):
        for j, (x, y) in enumerate(zip(old, new)):
            if x is None or y is None:
                continue
            assert x <= y
            if x == y:
                continue
            stats["rises"] += 1
            if j == 0 or j == len(old) - 1 or (i, j) in excluded:
                continue
            if old[j - 1] == y and B[j - 1][i] > B[j][i + 1]:
                r, d, t = j - 1, 1, B[j - 1][i]
            else:
                assert old[j + 1] == y and B[j + 1][i] < B[j][i + 1]
                r, d, t = j, -1, B[j][i + 1]
            a = p[i, r, y, d]
            b = q[r, i, t, d]
            assert b == q[r + 1, i, t, d]
            assert (a, b) not in charged
            charged.add((a, b))
            stats["charged"] += 1
            stats["positive_step" if d == 1 else "negative_step"] += 1
    return charged


def dissect(A, B, stats):
    """A stores u per column, B stores v per row."""
    w, h = len(A), len(B)
    if not w or not h:
        return []
    stats["arrays"] += 1
    p, q = paths(A, stats), paths(B, stats)
    right = jumps(A, B, p, q, stats)
    up = jumps(B, A, q, p, stats)
    # The first path advances in each sweep. Compare identities in (u,v) order.
    stats["pairs_in_both_sweeps"] += sum((b, a) in up for a, b in right)
    avoid = dirty(A)
    Z = [[(A[i][j], B[j][i]) for i in range(w)] for j in range(h)]
    vertices = 4
    vertices += sum(x != y for r in (Z[0], Z[-1]) for x, y in pairwise(r))
    vertices += sum(r[i] != s[i] for r, s in pairwise(Z) for i in (0, w - 1))
    stationary = set()
    for i, j in product(range(w - 1), range(h - 1)):
        a, b = Z[j][i : i + 2]
        c, d = Z[j + 1][i : i + 2]
        if (a == b and c == d) or (a == c and b == d):
            continue
        vertices += 1
        if (i, j) in avoid:
            continue
        if a[0] != b[0] or c[0] != d[0] or a[1] != c[1] or b[1] != d[1]:
            continue
        s, t = max(a[0], c[0]), max(a[1], b[1])
        dr = 1 if a[0] == s else -1
        dc = 1 if a[1] == t else -1
        x, y = p[i, j, s, dr], q[j, i, t, dc]
        assert x == p[i + 1, j, s, dr] and y == q[j + 1, i, t, dc]
        assert (x, y) not in stationary
        stationary.add((x, y))
    out = []
    active = {}
    for j, row in enumerate(Z + [[]]):
        next_active = {}
        for key in groups(row):
            next_active[key] = active.pop(key, j)
        for (l, r, label), first in active.items():
            out.append((l, r, first, j, label))
        active = next_active
    assert len(out) <= 2 * vertices
    assert sum((r - l) * (j - i) for l, r, i, j, _ in out) == w * h
    assert all(
        Z[y][x] == z
        for l, r, i, j, z in out
        for x, y in product(range(l, r), range(i, j))
    )
    stats["stationary"] += len(stationary)
    stats["vertices"] += vertices
    stats["parts"] += len(out)
    return [(l, i, r - l, j - i) for l, r, i, j, z in out if z != (None, None)]
