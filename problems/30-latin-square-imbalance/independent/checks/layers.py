"""Direct layered test with a small template and synthetic high ranks.

Compute every linear coefficient from the actual pair comparisons, independently
of the prefix formula. The test concerns Section 5 and does not assume that the
small list lengths meet the asymptotic hypotheses of Section 4.
"""
from collections import defaultdict
from random import Random
from baseline import half
from calibrate import rho, b, B, good, A, validate


def check(K, e):
    rng = Random(5917+K+e)
    N, H = b*K, B*K
    n = N+e
    w, l = 8, 7
    start = [2*K*rho[i % B]+(i//b if i % b < B else 2*K-1-i//b)+e-3
             for i in range(N)] + [n-3] + list(range(e-3)) + [n-2, n-1]
    assert sorted(start) == list(range(n))
    edit = start.copy()
    predictions = {}
    layers, r = divmod(H, e)
    matrices = 0
    for u, v, count in ((0, r, layers+1), (r, e-r, layers)):
        m = v//(b*w)
        if not m:
            continue
        group = b*w
        change = {}
        first = None
        for k in range(m):
            # The two time lists for each type have equal sums here because
            # we permute inside each short interval.
            xform = {}
            sums = defaultdict(list)
            reserve = defaultdict(list)
            cell = []
            for t in range(count):
                a = u+e*t+k*group
                for j in range(group):
                    for side, x in enumerate((a+j, N-1-a-j)):
                        i = x % B
                        if i in A:
                            continue
                        key = t, side, i
                        idx = t, j, side
                        xform[idx] = x
                        sums[key].append(idx)
                        if j >= b*(l-2):
                            reserve[key].append(idx)
                if t:
                    for j in range(2*b, (l-3)*b):
                        s = a+j
                        if (s % B in good and (n-s) % B in good and (2*s-n) % b):
                            cell.append((s, (t, j)))
            for key, points in sums.items():
                assert len(reserve[key]) >= 4
                vals = [start[xform[j]] for j in points]
                rng.shuffle(vals)
                for j, rank in zip(points, vals):
                    x = xform[j]
                    edit[x] = rank
                    change[j] = rank-start[x]
                assert sum(change[j] for j in points) == 0
            rows = {}
            for s, pos in cell:
                def coeff(x):
                    return -int(start[x] < start[(x+s) % n])-int(start[x] < start[(x-s) % n])
                row = {}
                for key, points in sums.items():
                    c = coeff(xform[reserve[key][-1]])
                    assert all(coeff(xform[idx]) == c for idx in reserve[key])
                    for idx in points:
                        gap = coeff(xform[idx])-c
                        if gap:
                            row[idx] = gap
                t, j = pos
                assert all((a, u) < pos for a, u, _ in row)
                assert [row.get((t, j-d, v), 0)
                        for d in (1, 2) for v in (0, 1)] == [-1, -1, -1, 0]
                rows[pos] = row
                predictions[s] = sum(z*change[idx] for idx, z in row.items())
            if first is None:
                first = rows
                matrices += 1
            assert first == rows
            # Isolate the two leading coordinates and an arbitrary nonzero
            # target in every row in succession. Repair the sums at the end.
            for fixed in rows:
                t0, j0 = fixed
                col0, col1 = (t0, j0-1, 0), (t0, j0-1, 1)
                x = defaultdict(int)
                x[t0, j0-2, 0], x[t0, j0-2, 1] = -9, 9
                x[col0], x[col1] = 12, -3
                for pos, row in rows.items():
                    t, j = pos
                    if pos > fixed:
                        x[t, j-1, 0] = sum(c*x[idx] for idx, c in row.items())-1
                for key, points in sums.items():
                    x[reserve[key][-1]] -= sum(x[idx] for idx in points)
                    assert sum(x[idx] for idx in points) == 0
                assert (x[col0], x[col1]) == (12, -3)
                for pos, row in rows.items():
                    assert sum(c*x[idx] for idx, c in row.items()) == int(pos > fixed)
    assert sorted(edit) == list(range(n)) and predictions
    nonzero = 0
    for s, delta in predictions.items():
        assert half(edit, s)-half(start, s) == delta
        nonzero += delta != 0
    assert nonzero
    return n, matrices, len(predictions), nonzero


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    validate()
    for z in (7, 19, 24):
        print("order, matrices, changes, nonzero", *check(364, 40*b+z), flush=True)
