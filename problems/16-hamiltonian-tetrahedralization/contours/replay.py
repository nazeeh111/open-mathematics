"""Replay the proofs and verify the finite witnesses using integer arithmetic."""

import json
import sys
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, pairwise, product
from pathlib import Path

from chains import OPEN_ORDER, local, make
from local import P, direct, disk, flip, hull, specimen
from rounds import check_rounds
from seed import BLUE, FACETS, POSITIONS, finite_chart
from switches import Disk, determinant, key, relink
from terminal import cover


def det2(u, v, w):
    return (v[0] - u[0]) * (w[1] - u[1]) - (v[1] - u[1]) * (w[0] - u[0])


def prism_check(dual):
    """Reconstruct the two Tutte fragments and the labelled prism."""
    left = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 15, 16, 37)
    right = (36, 31, 35, 32, 28, 33, 27, 26, 30, 29, 22, 25, 24, 23, 34)
    mapping = dict(zip(left, right))

    def cycle(vertices):
        return {key(a, b) for a, b in pairwise(vertices + vertices[:1])}

    def induced(nodes):
        return {key(a, b) for a in nodes for b in dual[a] if b in nodes}

    picture = cycle((11, 6, 4, 7, 10, 15, 16, 8, 9)) | cycle((1, 37, 0, 2, 3))
    picture.update([(5, 6), (5, 9), (0, 5), (1, 7), (4, 37), (2, 8), (3, 15)])
    assert induced(left) == picture
    assert induced(right) == {key(mapping[a], mapping[b]) for a, b in picture}
    for nodes, expected in [
        (left, {(11, 12), (10, 13), (16, 17)}),
        (right, {(25, 20), (22, 18), (23, 21)}),
    ]:
        assert {(a, b) for a in nodes for b in dual[a] if b not in nodes} == expected
    L, R = -1, -2

    def contract(v):
        return L if v in left else R if v in right else v

    contracted = {
        key(contract(a), contract(b))
        for a, b in induced(range(38))
        if contract(a) != contract(b)
    }
    outer, inner = (L, 17, 20, 19, 13), (12, 18, R, 21, 14)
    assert contracted == cycle(outer) | cycle(inner) | {key(a, b) for a, b in zip(outer, inner)}

    # Count through paths on one fragment, including both allowable pairs.
    def walks(v, unused, end):
        if v == end:
            return int(not unused)
        return sum(walks(w, unused - {w}, end) for w in dual[v] & unused)

    counts = [walks(a, set(left) - {a}, b) for a, b in ((10, 11), (10, 16), (11, 16))]
    assert counts == [2, 0, 4]
    print("Tutte fragments, prism and path counts", counts)


def roof_check():
    Z, T, _, _ = local()
    assert len(Z) == 28 and len(T) == 49
    assert Z[7] == (Q(6754, 4753), Q(13508, 4753), Q(-2, 4753))
    assert min(h for _, _, h in Z.values()) == Q(-2, 4753)
    assert all(0 <= x <= y for x, y, h in Z.values())
    for v in (1, 7, 9):
        x, y, h = Z[v]
        assert h == -x / 3377
    for v in (2, 7, 9):
        x, y, h = Z[v]
        assert h == -(y - x) / 3377
    magnitudes = []
    for t in T:
        triangle = [Z[i] for i in t]
        area = det2(*triangle)
        for j, q in Z.items():
            if j in t:
                continue
            z = determinant(*triangle, q)
            assert area * z < 0
            magnitudes.append(abs(z))
    assert len(magnitudes) == 1225 and min(magnitudes) > Q(1, 10**18)
    print("Combined disk supports", len(magnitudes), "minimum determinant", min(magnitudes))


def table_check():
    T = FACETS
    Z = POSITIONS
    assert len(Z) == 21 and len(T) == len(set(T)) == 37
    retained = []
    for t in combinations(range(len(Z)), 3):
        triangle = [Z[i] for i in t]
        area = det2(*triangle)
        if area and all(
            area * determinant(*triangle, q) < 0 for i, q in enumerate(Z) if i not in t
        ):
            retained.append(t)
    assert retained == T
    assert (
        min(
            abs(determinant(*(Z[i] for i in (*t, j))))
            for t in T
            for j in range(len(Z))
            if j not in t
        )
        == 7753502
    )
    # These disjoint, strictly supported projections fill the whole rim.
    assert sum(abs(det2(*(Z[i] for i in t))) for t in T) == 10**12
    assert all(x > 0 and y > 0 and x + y < 10**6 and h < 0 for x, y, h in Z[3:])
    for a, b, c, d in [(5, 6, 0, 9), (0, 9, 5, 6)]:
        assert det2(Z[a], Z[b], Z[c]) * det2(Z[a], Z[b], Z[d]) < 0
    dual = [{i for i, s in enumerate(T) if len(set(t) & set(s)) == 2} for t in T]
    ports = {i for i, z in enumerate(dual) if len(z) == 2}
    assert len(ports) == 3 and all(len(v) in (2, 3) for v in dual)
    for u in ports:
        dual[u].add(37)
    dual.append(ports)
    assert all(len(v) == 3 for v in dual)
    prism_check(dual)
    # Exhaust all Hamiltonian cycles with a fixed first node.
    masks = [sum(1 << i for i in z) for z in dual]
    count = 0

    def visit(x, S):
        nonlocal count
        count += 1
        if not S:
            return bool(masks[x] & 1)
        avail = S | 1 | (1 << x)
        todo = S
        while todo:
            b = todo & -todo
            if (masks[b.bit_length() - 1] & avail).bit_count() < 2:
                return False
            todo ^= b
        return any(visit(y, S ^ (1 << y)) for y in dual[x] if S & (1 << y))

    assert not visit(0, (1 << 38) - 2)
    assert count == 30287
    # Exactly two initial contours and one useful center.
    p = Disk(finite_chart(), 21, T)
    c = {i: int(i in BLUE) for i in p.N}
    k, X = p.analyze(c)
    assert k == 2 and list(X) == [5] and p.solve(c) == (1, {5})
    assert p.D[X[5].miss] == (5, 6, 9)
    assert p.build(c, {5})["moves"] == [(5, 6)]
    print("37-triangle disk, capped dual has no Hamiltonian cycle, prefixes", count)
    return count


def homogeneous_check(d, c):
    def scaled(j, unit=False):
        result = []
        for i, v in enumerate(d.P):
            k = (-1 if j == i else 1) * (1 if unit else i + 1)
            result.append(tuple(k * x for x in (*v, 1)))
        return result

    for rows in [scaled(5, True)] + [scaled(j) for j in range(-1, len(d.P))]:
        e = Disk(rows, d.p, d.D)
        assert e.P == d.P and e.moves == d.moves
        assert e.solve(c) is None and e.solve(c, pair_color=1) == (3, {7, 8})
        assert e.solve(c, pair_color=1, allowed={7}) is None
    for invalid in (d.P[0], (*d.P[0], 0)):
        rows = scaled(5)
        rows[0] = invalid
        try:
            Disk(rows, d.p, d.D)
        except ValueError:
            continue
        raise AssertionError("Invalid point chart was accepted")
    print("Equivalent homogeneous representatives", len(d.P) + 2, "invalid charts rejected", 2)


def common_tip_check():
    """Two opposite hosts can share their outer tip even for a strict central flip."""
    B, h, r, x, A, y, z, k, w = range(9)
    points = [(0, 0, 1), (60, 0, 1), (0, 60, 1)]
    triangles = {key(B, h, r)}
    # Insert in the indicated triangle at positive barycentric weights.
    for tri, weights in [
        ((B, h, r), (1, 1, 1)),
        ((x, B, r), (3, 7, 2)),
        ((A, B, r), (3, 11, 1)),
        ((x, h, r), (1, 1, 1)),
        ((y, A, r), (1, 1, 1)),
        ((y, k, r), (1, 1, 1)),
    ]:
        m = len(points)
        row = [
            sum(Q(s, sum(weights)) * points[i][j] for s, i in zip(weights, tri))
            for j in range(3)
        ]
        row[2] -= Q(1, 10**m)
        points.append(tuple(row))
        triangles.remove(key(*tri))
        triangles.update(key(m, *e) for e in combinations(tri, 2))
    for tri in triangles:
        rows = [points[i] for i in tri]
        assert all(
            det2(*rows) * determinant(*rows, q) < 0
            for j, q in enumerate(points)
            if j not in tri
        )
    d = Disk([(a, b, 1, c) for a, b, c in points] + [(0, 0, 0, 1)], 9, sorted(triangles))
    color = {i: int(i in (A, B, z, w)) for i in d.N}
    chosen = {x, y}
    final = d.toggle(color, chosen)
    missing = {d.D[i] for i in set(range(len(d.D))) - d.contour(final).keys()}
    assert missing == {key(x, A, B), key(y, A, B)}
    assert key(x, A, r) in triangles and key(y, B, r) in triangles
    assert d.moves[key(B, A)] == (x, y, True)
    assert d.paired_corners(x, y, A, B) is None
    assert d.solve(color, pair_color=1, allowed=chosen) is None
    try:
        d.build(color, chosen, joint=[(x, y)])
    except ValueError as exc:
        assert "three-flip" in str(exc)
    else:
        raise AssertionError("Accepted a replacement with a repeated host tip")
    print("Strict central exchange with a common host tip excluded")


def local_check():
    Q0 = P.copy()
    Q0[9] = (0, -4, 15)
    d = disk(Q0, 0)
    assert len(d.D) == 13 and set(d.outer) == {(1, 3), (1, 9), (2, 9), (2, 4), (3, 4)}
    c = {i: int(i in (5, 6, 9, 10)) for i in d.N}
    k, X = d.analyze(c)
    assert k == 3 and set(X) == {7, 8}
    assert d.solve(c) is None and direct(d, c, k, X) == (1, (float("inf"), None))
    assert d.solve(c, pair_color=1) == (3, {7, 8})
    assert all(not x.side and x.central for x in X.values())
    homogeneous_check(d, c)
    built = d.build(c, {7, 8}, joint=[(7, 8)])
    assert built["order"] == OPEN_ORDER and built["moves"] == [(5, 6), (5, 7), (6, 8)]
    ports = {d.E[(1, 9)][0], d.E[(2, 9)][0]}
    s, t = ports
    G = [{i for i, f in enumerate(d.D) if len(set(f) & set(e)) == 2} for e in d.D]
    count = 0

    def visit(x, S):
        nonlocal count
        if x == t:
            count += 1
            # No projected path has all omitted faces next to a legal host.
            assert any(
                not any(e in d.moves and set(d.E[e]) & S for e in combinations(d.D[i], 2))
                for i in set(range(len(d.D))) - S
            )
            return
        for y in G[x] - S:
            visit(y, S | {y})

    visit(s, {s})
    assert count == 11
    print("Small disk, endpoint paths before choosing hosts", count)
    cells = {key(0, *t) for t in d.D}
    signs = []
    for u, v, x, y in (
        (1, 5, 3, 7),
        (3, 5, 1, 8),
        (5, 7, 1, 6),
        (5, 8, 3, 6),
        (5, 6, 7, 8),
        (7, 5, 8, 1),
        (8, 6, 7, 4),
    ):
        row = tuple(d.det(x, y, a, b) for a, b in ((0, u), (u, v), (v, 0)))
        good = min(row) > 0 or max(row) < 0
        assert good == (len(signs) >= 4)
        signs.append(row)
        if good:
            cells = flip(d, cells, (0, u, v))
    assert cells == set(OPEN_ORDER) == set(specimen()["order"][1:])
    assert all(len(set(a) & set(b)) == 3 for a, b in pairwise(OPEN_ORDER))
    assert {0, 1, 9} <= set(OPEN_ORDER[0]) and {0, 2, 9} <= set(OPEN_ORDER[-1])
    assert signs == [
        (-1764, -156, 464),
        (1764, 156, -464),
        (1200, 24, -112),
        (-1200, -24, 112),
        (392, 16, 392),
        (588, 52, 464),
        (588, 52, 464),
    ]
    print("Piercing tests", signs)
    return signs


def verify_mesh(z):
    # Recompute supporting planes and boundary directly, using the supplied order.
    P = z["vertices"]
    V = range(len(P))
    cells = [key(*t) for t in z["order"]]
    assert len(set(cells)) == len(cells) and set().union(*cells) == set(V)
    tris = Counter(face for T in cells for face in combinations(T, 3))
    assert all(n in (1, 2) for n in tris.values())
    outer = {t for t, n in tris.items() if n == 1}
    assert outer == {key(*t) for t in z["facets"]}
    assert all(len(set(a) & set(b)) == 3 for a, b in pairwise(cells))
    assert all(set(a) <= set(b) for a, b in zip(z["marks"], [cells[0], cells[-1]]))

    @lru_cache(None)
    def det(f, i):
        return determinant(*(P[v] for v in f), P[i])

    facets = set()
    for f in outer:
        values = [det(f, i) for i in V]
        assert (min(values) == 0) != (max(values) == 0)
        facets.add(frozenset(i for i, t in enumerate(values) if not t))
    assert all(frozenset.intersection(*(F for F in facets if i in F)) == {i} for i in V)
    assert sum(len(f) == 4 for f in facets) == z["quadrangles"]
    edges = {f & g for f, g in combinations(facets, 2) if len(f & g) == 2}
    assert len(P) - len(edges) + len(facets) == 2
    for F in facets:
        faces = [t for t in outer if set(t) <= F]
        assert len(faces) == len(F) - 2
        n = Counter(frozenset(e) for t in faces for e in combinations(t, 2))
        assert {e for e in n if n[e] == 1} == {e for e in edges if e <= F}
    volumes = [abs(det(t[:3], t[3])) for t in cells]
    assert min(volumes) > 0 and sum(volumes) == sum(abs(det(f, 0)) for f in outer)
    # For each pair, clip every edge in each direction to the other tetrahedron.
    half = []
    for a in cells:
        rows = []
        for v in a:
            f = tuple(w for w in a if w != v)
            sgn = 1 if det(f, v) > 0 else -1
            rows.append([sgn * det(f, i) for i in V])
        half.append(rows)
    for a, b in combinations(range(len(cells)), 2):
        common = set(cells[a]) & set(cells[b])
        for i, j in ((a, b), (b, a)):
            for x, y in combinations(cells[i], 2):
                if x in common and y in common:
                    continue
                lo, hi = 0, 1
                for row in half[j]:
                    s, t = row[x], row[y]
                    if s < 0 and t < 0:
                        lo, hi = 1, 0
                        break
                    if s < 0:
                        lo = max(lo, Q(-s, t - s))
                    if t < 0:
                        hi = min(hi, Q(s, s - t))
                    if lo > hi:
                        break
                assert lo > hi or x in common and hi == 0 or y in common and lo == 1
    print(
        "Geometry",
        len(V),
        "vertices",
        len(cells),
        "cells",
        z["quadrangles"],
        "quadrilateral facets",
        len(cells) * (len(cells) - 1) // 2,
        "pair intersections",
        "volume times six",
        sum(volumes),
    )


def check_nullity(n=5):
    def match(L):
        if not L:
            yield ()
            return
        for j in range(1, len(L)):
            for M in match(L[1:j] + L[j + 1 :]):
                yield ((L[0], L[j]),) + M

    total = 0
    for m in range(1, n + 1):
        for M in match(tuple(range(2 * m))):
            total += 1
            # One label for each interval following an endpoint.
            labels = tuple(range(2 * m))
            for i, j in M:
                labels = relink(labels, i, j) or labels
                labels = relink(labels, i - 1, j - 1) or labels
            elim = {}
            for i, (a, b) in enumerate(M):
                row = (1 << i) | sum(
                    1 << j for j, (c, d) in enumerate(M) if (a < c < b) != (a < d < b)
                )
                while row and row.bit_length() in elim:
                    row ^= elim[row.bit_length()]
                if row:
                    elim[row.bit_length()] = row
            assert len(set(labels)) == 1 + m - len(elim)
    if n == 5:
        assert total == 1069
    print("Chord diagrams", total)


def check_groups():
    # All subgraphs of the three-cell group, with its four labeled external
    # ports. Nodes 0 and 1 are the two outer cells, node 2 is the middle cell.
    edges = [(0, 1), (1, 2), (2, 0), (0, 3), (0, 4), (1, 5), (1, 6)]
    counts = Counter()
    for active in product((False, True), repeat=len(edges)):
        used = [e for e, b in zip(edges, active) if b]
        degrees = Counter(v for e in used for v in e)
        if max(degrees.values(), default=0) > 2 or all(active[:3]):
            continue
        ends = 6 - sum(degrees[i] for i in range(3))
        left = active[3] + active[5]
        right = active[4] + active[6]
        if ends == 0:
            assert active[1] and active[2] and left + right == 2
        if ends == 1:
            assert sorted((left, right)) in ([0, 1], [1, 2])
        # If two visits each have two exits, both are single outer cells
        # and the middle cell is a discarded singleton path.
        if all(active[3:]):
            assert not any(active[:3]) and degrees[2] == 0 and ends == 2
        counts[ends] += 1
    print("Three-cell forest patterns by end count", sorted(counts.items()))


def palette_check():
    """All valid initial colorings, up to reversal, and all allowed-site subsets."""
    open_points = P.copy()
    open_points[9] = (0, -4, 15)
    cases = [disk(open_points, 0), disk(P, 0)]
    for z in json.loads(Path(__file__).with_name("small.json").read_text()).values():
        cases.append(Disk(z["points"], z["apex"], z["disk"]))
    counts = Counter()
    for d in cases:
        sites = sorted(d.N)
        for values in product((0, 1), repeat=len(sites) - 1):
            c = dict(zip(sites, (0,) + values))
            if len(d.rim_marks(c)) not in (0, 2):
                continue
            if any(c[a] == c[b] == c[z] for a, b, z in d.D):
                continue
            counts["colorings"] += 1
            k, X = d.analyze(c)
            for size in range(len(X) + 1):
                for allowed in combinations(X, size):
                    counts["instances"] += 1
                    restricted = {x: X[x] for x in allowed}
                    _, (best, I) = direct(d, c, k, restricted)
                    sol = d.solve(c, allowed=allowed)
                    assert (sol is None) == (I is None)
                    if sol:
                        assert best == sol[0]
                        d.build(c, sol[1])
                        counts["feasible"] += 1
                    for color in (0, 1):
                        _, (expected, tree) = direct(d, c, k, restricted, pair_color=color)
                        answer = d.solve(c, True, color, allowed=allowed)
                        assert (tree is None) == (answer is None)
                        if answer is None:
                            assert not sol
                            continue
                        cost, selected, groups, _ = answer
                        joint = [g.sites for g in groups if g.cost == 3]
                        result = d.build(c, selected, joint=joint)
                        assert len(result["moves"]) == cost == expected <= best
                        counts["joint repairs"] += len(joint)
    assert (counts["colorings"], counts["instances"], counts["feasible"]) == (79, 360, 281)
    assert counts["joint repairs"] > 0
    print("Selections compared with direct host enumeration", dict(counts))


def check_small():
    for name, z in json.loads(Path(__file__).with_name("small.json").read_text()).items():
        d = Disk(z["points"], z["apex"], z["disk"])
        c = {x: int(x in z["color1"]) for x in d.N}
        k, X = d.analyze(c)
        tests, (cost, I) = direct(d, c, k, X)
        opt = d.solve(c, True)
        assert cost == opt[0] and tests
        if name == "pair":
            assert cost == 0 and any(len(G.sites) == 2 for G in opt[2])
        if name == "flat":
            assert cost == 1
        rows = [[(-1) ** i * (i + 1) * t for t in (*v, 1)] for i, v in enumerate(z["points"])]
        homogeneous = Disk(rows, z["apex"], z["disk"])
        assert homogeneous.solve(c) == d.solve(c)
        ans = d.build(c, opt[1])
        assert homogeneous.build(c, opt[1]) == ans
        assert json.loads(json.dumps(ans)) == z["solution"]
        if name == "flat":
            assert len(ans["moves"]) == 1 and not d.moves[ans["moves"][0]][2]
        oldfaces = {key(d.p, *e) for e in d.outer} | set(d.D)
        for e in ans["moves"]:
            x, y, strict = d.moves[e]
            if strict:
                continue
            oldfaces.difference_update(d.D[i] for i in d.E[e])
            oldfaces.update(key(x, y, u) for u in e)
        for t in d.D:
            h = [d.det(*t, i) for i in d.N] + [d.det(*t, d.p)]
            assert min(h) == 0 or max(h) == 0
        assert all(len(F) in (3, 4) for F in hull(d.P))
        verify_mesh(
            dict(
                vertices=d.P,
                order=ans["order"],
                facets=oldfaces,
                quadrangles=sum(len(F) == 4 for F in hull(d.P)),
                marks=[[d.p, *e] for e in ans["marks"]],
            )
        )


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    table_check()
    roof_check()
    local_check()
    common_tip_check()
    check_rounds(6)
    palette_check()
    check_nullity()
    check_groups()
    check_small()
    for flat in (False, True):
        z = make(4, flat, compact=True)
        loc = Path(__file__).with_name("n107" + ("-flat" if flat else "") + ".json")
        if "--write-fixtures" in sys.argv and not loc.exists():
            with loc.open("x") as f:
                f.write(json.dumps(z) + "\n")
        assert json.loads(loc.read_text()) == json.loads(json.dumps(z))
        print("Initial path cover lengths", [len(row) for row in cover(z)])
        verify_mesh(z)
    for flat in (False, True):
        z = make(5, flat)
        lengths = [len(p) for p in cover(z)]
        assert lengths == [98, 98, 49] and len(z["order"]) == 265
        print(
            "General integer construction",
            len(z["vertices"]),
            "vertices,",
            z["quadrangles"],
            "quadrilaterals, initial paths",
            lengths,
        )
