"""An exact implementation of the convex tile criterion.

Use -1 for p. A row (x,y,h) with h>0 represents (x/h,y/h,1/h).
The input disk triangulates the far facets. Rim sides are ports.
"""

from collections import defaultdict
from fractions import Fraction as Q
from itertools import combinations, pairwise

from disk import Disk, Puncture, directed, edge, sides
from solid import check_solid, rows_at_origin
from test_disk import verify_link

pole = -1


def facet(v):
    return tuple(sorted(v))


def orient(rows):
    def area(a, b, c):
        x, y, _ = rows[a]
        u, v, _ = rows[b]
        r, s, _ = rows[c]
        return (u - x) * (s - y) - (v - y) * (r - x)

    def det(a, b, c, d):
        if d == pole:
            return area(a, b, c)
        if c == pole:
            return -area(a, b, d)
        if b == pole:
            return area(a, c, d)
        if a == pole:
            return -area(b, c, d)
        z = rows[a][2]
        return (
            (rows[d][2] - z) * area(a, b, c)
            - (rows[c][2] - z) * area(a, b, d)
            + (rows[b][2] - z) * area(a, c, d)
        )

    return area, det


def check_projection(rows, D):
    area, det = orient(rows)
    assert set(rows) == set(D.V) and pole not in rows
    assert all(w > 0 for _, _, w in rows.values())
    # Each rim side bounds a half-plane containing all sites.
    for u, v in directed(D.rim):
        assert all(area(u, v, w) >= 0 for w in D.V)
    for f in D.faces:
        assert area(*f) > 0
        assert all(det(*f, v) >= 0 for v in rows)


def groups(D, tiles, area):
    assert sorted(i for G in tiles for i in G) == list(range(len(D.faces)))
    for G in tiles:
        T = Disk([D.faces[i] for i in G], ())
        assert set(T.rim) == set(T.V)
        for u, v in directed(T.rim):
            assert all(area(u, v, w) > 0 for w in T.V if w not in (u, v))
    return [{D.faces[i] for i in G} for G in tiles]


def contact_choice(D, tiles, assigned):
    """assigned maps final piece indices to a requested crossing in each.
    Return None if the sufficient test fails for that assignment.
    """
    if not D.feasible():
        return None
    live = set()
    targeted = set()
    parts = list(D.split())
    for j, e in assigned.items():
        if not 0 <= j < len(parts) or not parts[j].matching or e not in parts[j].inner:
            return None
        targeted.update(parts[j].faces[i] for i in parts[j].at[e])
    for group in tiles:
        if group & targeted:
            continue
        if D.feasible({t for f in group for t in sides(f)}):
            return None
    for j, B in enumerate(parts):
        live.update(B.mark)
        if j in assigned:
            P = Puncture(B, assigned[j])
            for k in range(len(B.matching)):
                choice = P.via(k)
                if choice is not None:
                    break
            else:
                raise AssertionError("a strict piece rejected a prescribed side")
        else:
            choice = B.route()
        live.update(verify_link(B.faces, B.matching, choice))
    R = D.trace(live)
    assert set(D.mark) | set(verify_link(D.faces, D.matching, R)) == live
    return R


def absorb(rows, D, tiles, R):
    """Visit the missing triangles using one flip per triangle."""
    area, det = orient(rows)
    runs = [[facet((pole, *D.faces[i])) for i in run] for run in R]
    active = {D.faces[i] for run in R for i in run}
    events = []
    for tile in tiles:
        done = tile & active
        assert done
        todo = tile - done
        while todo:
            f, h = min((f, h) for f in todo for h in done if len(set(f) & set(h)) == 2)
            a, b = sorted(set(h) & set(f))
            (c,) = set(f) - {a, b}
            gate = {pole, a, b}
            # Identify the current cell across the chosen side.
            ((j, k),) = [
                (j, k)
                for j, run in enumerate(runs)
                for k, t in enumerate(run)
                if gate <= set(t)
            ]
            run = runs[j]
            source = run[k]
            (w,) = set(source) - gate
            assert (
                area(a, b, c) * area(a, b, w) < 0 and area(w, c, a) * area(w, c, b) < 0
            )
            left, right = D.matching[j]
            enter = set(source) & set(run[k - 1]) if k else {pole, *left}
            leave = (
                set(source) & set(run[k + 1]) if k + 1 < len(run) else {pole, *right}
            )
            assert len(enter) == len(leave) == 3 and enter != leave
            new = [facet((pole, w, c, u)) for u in (a, b)]
            if det(*f, w):
                new.append(facet((a, b, c, w)))
            (m,) = [t for t in new if enter <= set(t)]
            (n,) = [t for t in new if leave <= set(t)]
            assert m != n
            path = [m] + [t for t in new if t not in (m, n)] + [n]
            run[k : k + 1] = path
            events.append((source, f, path))
            done.add(f)
            todo.remove(f)
    return runs, events


def verify(rows, D, runs):
    """Signed face pairing and supporting boundary. Works with flat facets."""
    _, det = orient(rows)
    inc = defaultdict(list)
    cells = [c for L in runs for c in L]
    assert len(set(cells)) == len(cells)
    assert set().union(*map(set, cells)) == set(rows) | {pole}
    for t in cells:
        assert len(set(t)) == 4 and det(*t) != 0
        for f in combinations(t, 3):
            (q,) = set(t) - set(f)
            inc[f].append(det(*f, q))
    rim = set()
    for f, signs in inc.items():
        if len(signs) == 1:
            assert all(signs[0] * det(*f, x) >= 0 for x in (*rows, pole) if x not in f)
            if pole in f:
                rim.add(f[1:])
        else:
            assert len(signs) == 2 and signs[0] * signs[1] < 0
    assert rim == set(D.ports)

    # Compare actual six-volumes as rational numbers. The determinant
    # carries one homogeneous scale factor for each nonpole label.
    def volume(t):
        value = Q(abs(det(*t)))
        for v in t:
            if v != pole:
                value /= rows[v][2]
        return value

    outer = sum(
        volume((*f, pole)) for f, s in inc.items() if len(s) == 1 and pole not in f
    )
    original = sum(volume((*f, pole)) for f in D.faces)
    assert outer == original == sum(map(volume, cells))
    check_solid(rows_at_origin(rows), cells)
    assert len(runs) == len(D.matching)
    for run, (a, b) in zip(runs, D.matching):
        assert {pole, *a} <= set(run[0]) and {pole, *b} <= set(run[-1])
        assert all(len(set(t) & set(u)) == 3 for t, u in pairwise(run))


def build(rows, D, indices, assigned):
    check_projection(rows, D)
    tiles = groups(D, indices, orient(rows)[0])
    R = contact_choice(D, tiles, assigned)
    if R is None:
        return None
    runs, log = absorb(rows, D, tiles, R)
    verify(rows, D, runs)
    return runs, log


def strip(k, empty, parallel):
    """The two contact systems in the strip example."""
    rows = {}
    F = []
    tiles = []
    wanted = {}
    H = 100 * (k + 1) ** 2
    for t in range(k + 1):
        rows[2 * t] = (t, H - t * t, 1 + t * t)
        rows[2 * t + 1] = (t, t * t - H, 1 + t * t)
    topbottom = []
    for i in range(k):
        a, b, c, d = 2 * i, 2 * i + 1, 2 * i + 3, 2 * i + 2
        topbottom.append((edge(a, d), edge(b, c)))
        start = len(F)
        if i in empty:
            F.extend([(a, b, c), (a, c, d)])
            tiles.append([start, start + 1])
        else:
            x = 2 * (k + 1) + i
            t = Q(2 * i + 1, 2)
            rows[x] = (t, 0, 1 + t * t)
            # left, bottom, right, top
            F.extend([(a, b, x), (b, c, x), (c, d, x), (d, a, x)])
            tiles.extend([[start], [start + 1], [start + 2, start + 3]])
            wanted[x] = edge(b, x)
    D = Disk(F, topbottom if parallel else [((0, 1), (2 * k, 2 * k + 1))])
    assigned = {}
    for j, part in enumerate(D.split()):
        for x, e in wanted.items():
            if x in part.V:
                assigned[j] = e
    assert len(assigned) == k - len(empty)
    runs, log = build(rows, D, tiles, assigned)
    assert len(log) == len(wanted) and all(len(q) == 3 for _, _, q in log)
    cells = {c for run in runs for c in run}
    assert len(cells) == 5 * k - 3 * len(empty)
    return cells


def flat_test():
    # A quadrilateral with a common base plane. Its initial diagonal
    # gives the two terminals to one cell. One flat change suffices.
    rows = {0: (0, 0, 1), 1: (2, 0, 1), 2: (2, 2, 1), 3: (0, 2, 1)}
    T = Disk([(0, 1, 2), (0, 2, 3)], [((0, 1), (1, 2))])
    runs, changes = build(rows, T, [[0, 1]], {})
    assert len(changes) == 1 and len(changes[0][2]) == 2 and len(runs[0]) == 2


if __name__ == "__main__":
    flat_test()
    for k in (1, 2, 3, 7, 13):
        for flat in (set(), set(range(0, k, 3))):
            cells = strip(k, flat, False)
            assert cells == strip(k, flat, True)
            print(k, sorted(flat), len(cells), "cells, both contact systems verified")
