"""Rational projected disks, an explicit integer realization, and two parallel rounds."""

import json
import sys
from fractions import Fraction as Q
from math import lcm
from pathlib import Path

from local import P, disk, flip
from seed import BLUE, FACETS, POSITIONS, finite_chart
from switches import Disk, key

# Equation for the full open order, with 0 the apex and 10 the site a.
OPEN_ORDER = [
    (0, 1, 7, 9),
    (0, 1, 7, 8),
    (0, 4, 7, 8),
    (0, 4, 8, 10),
    (0, 3, 4, 10),
    (0, 3, 8, 10),
    (0, 3, 5, 8),
    (0, 1, 3, 5),
    (0, 1, 5, 8),
    (1, 5, 7, 8),
    (5, 6, 7, 8),
    (4, 6, 7, 8),
    (0, 4, 6, 7),
    (0, 2, 4, 6),
    (0, 2, 6, 7),
    (0, 2, 7, 9),
]


def local():
    points = P.copy()
    points[9] = (0, -4, 15)
    T = disk(points, 0).D
    Z = {}
    for i, (x, y, z) in enumerate(points[1:], 1):
        w = 100 - z
        Y = (Q(y, w) + Q(4, 85)) / (Q(4, 85) - Q(3, 88))
        X = Y / 2 + Q(44 * x, 3 * w)
        H = Q(1, w) - ((1 - Y) / 85 + Y / 88)
        Z[i] = (X, Y, H)
    assert Z[9] == (0, 0, 0) and Z[1] == (0, 1, 0) and Z[2] == (1, 1, 0)
    patch = Disk(finite_chart(), 21, FACETS)
    color = {i: int(i in BLUE) for i in patch.N}
    sol = patch.build(color, {5})
    assert sol["moves"] == [(5, 6)]
    mp = {0: 3, 1: 4, 2: 10, 21: 0, **{u: u + 8 for u in range(3, 21)}}
    for i in range(3, 21):
        X, Y, H = map(Q, POSITIONS[i])
        den = 10**6
        w = [den - X - Y, X, Y]
        assert all(t > 0 for t in w) and H < 0
        q = [sum(t * Z[v][j] / den for t, v in zip(w, (3, 4, 10))) for j in range(3)]
        q[-1] += H / 10**12
        Z[mp[i]] = tuple(q)
    T.remove((3, 4, 10))
    T.extend(key(*(mp[v] for v in t)) for t in patch.D)
    component = [key(*(mp[v] for v in t)) for t in sol["order"]]
    if 4 not in component[0]:
        component.reverse()
    assert {0, 4, 10} <= set(component[0]) and {0, 3, 10} <= set(component[-1])
    order = OPEN_ORDER
    i = order.index((0, 3, 4, 10))
    order = order[:i] + component + order[i + 1 :]
    c1 = {5, 6, 9, 10} | {mp[v] for v in patch.N if color[v]}
    assert len(T) == 49 and len(order) == 53
    return Z, T, order, c1


def round_rays(points):
    """Use the proven scale, rounding along each ray in a single integer step."""
    rows = []
    for point in points:
        d = lcm(*(t.denominator for t in point))
        rows.append(tuple(int(d * t) for t in point) + (d,))
    bound = max(2, max(abs(v) for row in rows for v in row))
    scale = 32 * bound**5
    result = []
    for a, b, c, d in rows:
        h = round(Q(scale, d))
        assert abs(Q(scale, h) - d) <= Q(d * d, scale)
        result.append((h * a, h * b, h * c))
    return result


def make(m, flat=False, *, compact=False):
    """Build an integer mesh. Compact rounding is for the two saved inputs."""
    assert m >= 1
    Z, T, order, c1 = local()
    eta = Q(1, 2 if flat else 4)
    scale = 10**26
    points = [(0, 0, 0)]
    tri = []
    sol = []
    labels = []
    rounds = [[], []]
    blue = set()
    for i in range(m):
        ids = {0: 0}
        if i:
            ids.update({1: labels[-1][2], 9: labels[-1][9]})
        for j, (X, Y, H) in Z.items():
            delta = eta + (i * i + 1 - eta) * Y + (2 * i + 1) * X
            a = (i * Y + X) / delta
            b = Y / delta
            h = 1 + H / delta + (2 * i + 1) * a - i * (i + 1) * b
            assert h > 0
            if not compact:
                q = (a / h, b / h, 1 / h)
            elif j in (1, 2, 3, 4, 9):
                # Scale each ray by an integer multiple to keep rim turns exact.
                L = lcm(a.denominator, b.denominator)
                z = round(scale / (L * h)) * L
                q = (int(a * z), int(b * z), z)
            else:
                q = tuple(round(scale * u / h) for u in (a, b, 1))
            if j in ids:
                assert points[ids[j]] == q
            else:
                ids[j] = len(points)
                points.append(q)
        labels.append(ids)

        def remap(a):
            return key(*(ids[i] for i in a))

        tri.extend(map(remap, T))
        sol.extend(map(remap, order))
        blue.update(ids[j] for j in c1)
        rounds[0].extend(map(remap, [(0, 5, 6), (0, 13, 14)]))
        rounds[1].extend(map(remap, [(0, 7, 5), (0, 8, 6)]))
    if not compact:
        points = round_rays(points)
    d = Disk(points, 0, tri)
    marks = [key(0, labels[0][1], labels[0][9]), key(0, labels[-1][2], labels[-1][9])]
    hulltri = tri + [key(0, *e) for e in d.outer]
    assert len(points) == 26 * m + 3 and len(hulltri) == 2 * len(points) - 4
    folds = set()
    for t in hulltri:
        vals = [d.det(*t, i) for i in range(len(points)) if i not in t]
        assert min(vals) >= 0 or max(vals) <= 0, ("support", t, min(vals), max(vals))
        if 0 in vals:
            assert len([v for v in vals if v == 0]) == 1 and 0 in t
            folds.add(frozenset(i for i in range(len(points)) if d.det(*t, i) == 0))
    assert len(folds) == (m - 1 if flat else 0)
    cells = {key(0, *t) for t in d.D}
    for seq in rounds:
        together = set()
        for face in seq:
            consumed = [t for t in cells if set(face) <= set(t)]
            assert len(consumed) == 2 and together.isdisjoint(consumed)
            together.update(consumed)
        for face in seq:
            cells = flip(d, cells, face)
    assert cells == set(sol) and len(sol) == len(cells) == 53 * m
    assert all(len(set(a) & set(b)) == 3 for a, b in zip(sol, sol[1:]))
    assert set(marks[0]) <= set(sol[0]) and set(marks[1]) <= set(sol[-1])
    c = {i: int(i in blue) for i in d.N}
    k, X = d.analyze(c)
    assert k == 3 * m + 1 and set(X) == {u[j] for u in labels for j in (7, 8, 13)}
    if m <= 6:
        assert d.solve(c) is None
        cost, selected, groups, _ = d.solve(c, details=True, pair_color=1)
        assert (cost, selected) == (4 * m, set(X))
        joint = [g.sites for g in groups if g.cost == 3]
        expanded = d.build(c, selected, joint=joint)
        assert len(joint) == m and expanded["order"] == sol
        assert {key(0, *e) for e in expanded["moves"]} == set().union(*rounds)
    for u in labels:
        for j in (7, 8):
            S = X[u[j]]
            assert not S.side and S.central
        assert X[u[13]].side
        for j in (5, 6):
            for r in (1, 3) if j == 5 else (2, 4):
                assert key(u[r], u[j]) not in d.moves
    return dict(
        vertices=points,
        apex=0,
        marks=marks,
        disk=tri,
        facets=hulltri,
        blocks=labels,
        color1=sorted(blue),
        contours=k,
        rounds=rounds,
        order=sol,
        quadrangles=len(folds),
    )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    m = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    flat = bool(int(sys.argv[2])) if len(sys.argv) > 2 else True
    z = make(m, flat)
    print(
        len(z["vertices"]),
        "vertices",
        len(z["order"]),
        "tetrahedra",
        z["quadrangles"],
        "quadrilateral facets",
    )
    if len(sys.argv) > 3:
        with Path(sys.argv[3]).open("x") as dest:
            json.dump(z, dest)
            dest.write("\n")
