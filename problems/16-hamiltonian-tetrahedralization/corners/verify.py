"""Validate coordinates, schedules and optimality independently of the generators.

No imports of angular.py, rounds.py or make.py. Use integer circuits for
moves, exact intersection/volume checks for meshes, and depth first paths.
"""

import json
import sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, pairwise
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from attachments.check import Geometry
from crossings.solid import check_solid

ROOT = Path(__file__).resolve().parent
TRI = [
    frozenset(map(int, t))
    for t in [
        "012",
        "023",
        "034",
        "045",
        "051",
        "156",
        "167",
        "172",
        "273",
        "378",
        "389",
        "394",
        "495",
        "596",
        "698",
        "687",
    ]
]
F = 1
RIM = (0, 2, 3)
MARK = [frozenset(s) for s in [(0, 2), (2, 3)]]
CHANGES = (5, 13, 14, 25)
if not __debug__:
    raise SystemExit("enable assertions")


def combinations_of(s, k):
    return {frozenset(t) for t in combinations(sorted(s), k)}


def adj(nodes, d):
    return {x: {y for y in nodes if len(x & y) == d} for x in nodes}


def graph_cycles(tris):
    """Direct path search from edge 02 to edge 23 after removing triangle 023."""
    real = set(tris) - {TRI[F]}
    start, end = [[t for t in real if e <= t] for e in MARK]
    (a,), (b,) = start, end
    nb = adj(real, 2)

    def extend(t, used):
        if t == b:
            yield used
        else:
            for s in nb[t] - used:
                yield from extend(s, used | {s})

    for used in extend(a, {a}):
        yield frozenset(i for i, t in enumerate(tris) if t in real - used)


def by_signs(g, a, b):
    """Strict five-point Radon test, using the signed cofactors."""
    if len(a & b) != 3:
        return None
    u = sorted(a | b)
    signs = [(-1) ** i * g.det(*v) for i, v in enumerate(combinations(u, 4))]
    # combinations omits vertices in reverse order.
    if not all(signs):
        return None
    pos = frozenset(v for v, w in zip(reversed(u), signs) if w > 0)
    if pos not in (a & b, a ^ b):
        return None
    return {(a | b) - {v} for v in a & b}


def order(rows, path):
    assert all(len(t) == 4 for t in path)
    assert all(len(a & b) == 3 for a, b in pairwise(path))
    return check_solid(rows, path)


def intersection(g, u, v):
    """Compare the two exact affine combinations at an exchange."""
    p, a, b = sorted(u & v, reverse=True)
    (c,) = u - v
    (d,) = v - u

    def mix(ids, values):
        weights = [q * g.points[i][3] for q, i in zip(values, ids)]
        assert all(w * sum(weights) > 0 for w in weights)
        return tuple(
            sum(
                w * Fraction(g.points[i][j], g.points[i][3])
                for w, i in zip(weights, ids)
            )
            / sum(weights)
            for j in range(3)
        )

    x = mix([p, a, b], [g.det(c, d, a, b), g.det(c, d, b, p), g.det(c, d, p, a)])
    y = mix([c, d], [g.det(p, a, b, d), -g.det(p, a, b, c)])
    assert x == y


def replay(r):
    rows = dict(enumerate(r["rows"]))
    n = len(rows)
    pole = n - 3
    assert tuple(r["rim"]) == RIM
    faces = [frozenset(t) for t in r["faces"]]
    assert len(set(faces)) == len(faces) == 2 * pole - 4 and TRI[F] in faces
    assert all(len(t) == 3 and max(t) < pole for t in faces)
    actual = Geometry(rows)
    cap = {i: rows[i] for i in range(pole)}
    q = Geometry(cap)
    support = Counter(q.support(t) for t in faces)
    assert q.support(TRI[F]) == TRI[F]
    assert None not in support
    assert all(w == len(f) - 2 for f, w in support.items())
    bigger = {s for s in support if len(s) > 3}
    assert bigger == (
        {frozenset((0, 1, 2, 5))} if r["name"] == "quadrilateral" else set()
    )
    assert set(Counter(e for t in faces for e in combinations_of(t, 2)).values()) == {2}
    for t in faces:
        a = next(i for i in cap if i not in q.support(t))
        v = actual.det(*t, a) * actual.det(*t, pole)
        assert v < 0 if t == TRI[F] else v > 0
    first = actual.det(*TRI[F], pole)
    assert all(actual.det(*TRI[F], i) * first > 0 for i in (pole + 1, pole + 2))
    old = list(map(frozenset, r["old"]))
    retained = {old[0], old[-1]}
    assert len(old) == 3 and old[1] == TRI[F] | {pole}
    expected = [m | {pole} for m in MARK]
    assert [a & b for a, b in pairwise(old)] == expected
    host = set().union(*old)
    assert host == TRI[F] | {pole, pole + 1, pole + 2}
    assert TRI[F] in order({v: rows[v] for v in host}, old)
    new = list(map(frozenset, r["order"]))
    assert new[:: len(new) - 1] == [old[0], old[2]]
    assert [new[0] & new[1], new[-2] & new[-1]] == expected
    all_facets = order(rows, new)
    outer_edges = set().union(
        *(combinations_of(t, 2) for t in all_facets if len(t) == 3)
    )
    assert combinations_of(TRI[F], 2) <= outer_edges
    section = set().union(*(set(t) for t in faces))
    assert section == set(range(pole))
    cone = {f | {pole} for f in faces if f != TRI[F]}
    cells = cone.copy()
    hull = check_solid({i: rows[i] for i in range(pole + 1)}, cells)
    assert all(m in hull for m in expected)
    assert check_solid(rows, cells | retained) == all_facets
    for day in r["rounds"]:
        removed, added = set(), set()
        for pair in day:
            a, b = map(frozenset, pair)
            assert {a, b} <= cells - removed
            patch = by_signs(actual, a, b)
            assert patch and len(patch) == 3 and not patch & added
            intersection(actual, a, b)
            removed.update((a, b))
            added.update(patch)
        assert len(removed) == 2 * len(day) and not added & cells
        cells = (cells - removed) | added
        assert check_solid(rows, cells | retained) == all_facets
    assert cells == set(new[1:-1])
    assert order({i: rows[i] for i in range(pole + 1)}, new[1:-1]) == hull
    red = set(r["red"])
    C = r["cycle"]
    assert len(C) == len(set(C)) and faces[C[0]] == TRI[F]
    assert [faces[C[j]] & TRI[F] for j in (1, -1)] == MARK
    for i, j in pairwise(C + C[:1]):
        assert len(faces[i] & faces[j]) == 2 and len(faces[i] & faces[j] & red) == 1
    assert set(C) == {i for i, t in enumerate(faces) if 0 < len(t & red) < 3}
    if n == 28:
        serial = r["name"].endswith("serial")
        assert red.intersection(range(10)) == (
            {0, 3, 5, 6} if serial else {0, 1, 3, 5, 8}
        )
        if serial:
            # Check the exact eight-cell interval of equation (5), in either direction.
            segment = list(
                map(
                    frozenset,
                    (
                        (25, 7, 16, 6),
                        (25, 7, 16, 2),
                        (25, 1, 16, 2),
                        (25, 1, 15, 16),
                        (7, 1, 15, 16),
                        (7, 15, 16, 6),
                        (25, 15, 16, 6),
                        (25, 1, 15, 6),
                    ),
                )
            )
            assert (
                sum(
                    new[k : k + 8] in (segment, segment[::-1])
                    for k in range(len(new) - 7)
                )
                == 1
            )
        assert list(map(len, r["rounds"])) == ([1, 1] if serial else [3])
        assert len(C) == 43 and len(new) == (49 if serial else 50)
    else:
        assert n == 13 and len(C) == 15 and len(new) == 18
    print(
        r["name"],
        "marks",
        len(expected),
        "schedule",
        list(map(len, r["rounds"])),
        "order",
        len(new),
    )
    return actual, faces


def path_count(cells, pole):
    start, end = [
        [i for i, a in enumerate(cells) if a >= mark | {pole}] for mark in MARK
    ]
    (s,), (e,) = start, end
    neighbors = [[j for j, b in enumerate(cells) if len(a & b) == 3] for a in cells]

    @lru_cache(None)
    def rec(u, remaining):
        if u == e:
            return int(not remaining)
        return sum(
            rec(v, remaining ^ (1 << v)) for v in neighbors[u] if (remaining >> v) & 1
        )

    n = rec(s, (1 << len(cells)) - 1 - (1 << s))
    rec.cache_clear()
    return n


def direct(g, faces):
    """Try every disjoint simultaneous move set on the actual cone."""
    p = 10
    base = frozenset(t | {p} for t in faces if t != TRI[F])
    moves = []
    for a, b in combinations(base, 2):
        patch = by_signs(g, a, b)
        if patch:
            moves.append(({a, b}, patch, False))
    for v in range(p):
        star = {t for t in base if v in t}
        if len(star) != 3:
            continue
        link = frozenset().union(*star) - {v, p}
        if len(link) == 3 and by_signs(g, link | {p}, link | {v}) == star:
            moves.append((star, {link | {p}, link | {v}}, True))
    hist = Counter()
    tries = 0

    def dfs(i, free, new, count, has_reverse):
        nonlocal tries
        if i == len(moves):
            tries += 1
            h = path_count(sorted(free | new, key=sorted), p)
            assert not (has_reverse and h)
            if h:
                hist[count] += h
            return
        dfs(i + 1, free, new, count, has_reverse)
        rem, add, rev = moves[i]
        if rem <= free:
            dfs(i + 1, free - rem, new | add, count + 1, has_reverse or rev)

    dfs(0, base, set(), 0, False)
    print("direct schedules", tries, "polynomial", sorted(hist.items()))
    return [hist[k] for k in range(max(hist) + 1)]


def check_local(r, g):
    """Check local classes and protected corners without searching for them."""
    assert list(map(frozenset, r["faces"])) == TRI
    n = len(TRI)
    nb = [[i for i, a in enumerate(TRI) if len(a & b) == 2] for b in TRI]
    allow = {tuple(v) for v in r["licenses"]}
    assert len(allow) == len(r["licenses"])
    for v, i in allow:
        assert v in TRI[i] and v not in RIM and i != F

        def available(j, i=i, v=v):
            if j == F or not by_signs(g, TRI[i] | {10}, TRI[j] | {10}):
                return False
            test = TRI[j] - TRI[i] if v in TRI[j] else TRI[j]
            return not any((x, j) in allow for x in test)

        assert any(available(j) for j in nb[i])
    chosen = {}
    gaps = {}
    for v, a, b, t in r["assignment"]:
        assert a != b and a not in chosen and b not in chosen
        assert v in TRI[a] & TRI[b]
        if t is None:
            assert a in nb[b]
        else:
            assert (v, t) in allow and a in nb[t] and b in nb[t]
            assert t not in gaps
            gaps[t] = v
        chosen[a] = chosen[b] = v
    assert chosen[F] == chosen[2] == 3
    assert sorted(chosen) == list(range(n))
    assert Counter(chosen.values()) == Counter(
        {i: 2 for i in range(10) if i not in {0, 2}}
    )
    assert set(gaps) == set(range(n)) - set(r["cycle"])
    for v in set(range(10)) - set(RIM):
        remain = {i for i in range(n) if i not in (F, 2) and v in TRI[i]}
        for a in remain:
            group = {a}
            todo = [a]
            for b in todo:
                for c in remain - group - set(nb[b]):
                    if b == c:
                        continue
                    if all((v, t) not in allow for t in set(nb[b]) & set(nb[c])):
                        group.add(c)
                        todo.append(c)
            assert not group.intersection(nb[a])


def grouped(g, real, omitted):
    """Replay the contracted base independently of the generator."""
    assert real.count(TRI[F]) == 1
    tips = set(range(10, 25))
    parent = {}
    for i, t in enumerate(TRI):
        if i == F:
            continue
        (tip,) = [
            v for v in tips if all(e | {v} in real for e in combinations_of(t, 2))
        ]
        tips.remove(tip)
        parent[i] = {e: e | {tip, 25} for e in combinations_of(t, 2)}
    assert not tips and len(real) == 46
    blocked = set()
    for i, j in combinations(parent, 2):
        e = TRI[i] & TRI[j]
        if len(e) == 2 and not by_signs(g, parent[i][e], parent[j][e]):
            blocked.add((i, j))
    candidates = [
        holes
        for holes in omitted
        if all(len(TRI[i] & TRI[j]) != 2 for i, j in combinations(holes | {F}, 2))
    ]
    ok = [
        holes for holes in candidates if not any(holes.intersection(e) for e in blocked)
    ]
    print("intergroup exclusions", sorted(blocked), "admissible", len(ok))
    return sorted(blocked), min((3 * len(s) for s in ok), default=None)


def table(s):
    """Independently reconstruct every row in the 28-point formula."""
    xyz = [
        (0, 0, 100),
        (24, -12, 86),
        (50, 0, 100),
        (0, -50, 100),
        (5, -18, 90),
        (10, -15, 87),
        (14, -26, 87),
        (21, -24, 88),
        (9, -35, 91),
        (7, -27, 89),
    ]
    rows = [[x, y, 50, w] for x, y, w in xyz]
    pairs = [(0, 7), (3, 12), (4, 5), (9, 10), (14, 15)]
    other = dict(pairs + [(j, i) for i, j in pairs])
    p = [0, 0, 0, 1]
    for i, f in enumerate(TRI):
        if i == 1:
            continue
        opposite = f - TRI[other[i]] if i in other else set()
        rows.append(
            [
                2 * sum(rows[v][j] * (24 if v in opposite else 1) for v in f) - p[j]
                for j in range(4)
            ]
        )
    for i, row in enumerate(rows):
        for j in range(4):
            row[j] *= 10000
            if j != 3:
                row[j] += ((i + 2) ** (j + 1) + 7 * (i + 2) ** (j + 4)) % 103 - 52
    rows[13] = [
        5434447723480201 + s,
        -4315732337977024,
        49207334788126918,
        94018605440417898,
    ]
    rows.append(p)
    for i, k in [(0, 1), (3, 2)]:
        rows.append(
            [
                10**5 * (rows[i][j] + rows[2][j] + k * 10**6 * p[j])
                - sum(rows[v][j] for v in (0, 2, 3, 25))
                for j in range(4)
            ]
        )
    return rows


def main():
    data = json.loads(Path(__file__).with_name("splices.json").read_text())
    assert [d["name"] for d in data] == [
        "triangles",
        "quadrilateral",
        "motion-0-serial",
        "motion-1-serial",
        "motion-2-serial",
        "motion-2-parallel",
    ]
    omissions = list(graph_cycles(TRI))
    assert [] != omissions and all(omissions)
    hits = sum(
        set().union(*(t for i, t in enumerate(TRI) if i not in holes)) == set(range(10))
        for holes in omissions
    )
    candidates = [
        holes
        for holes in omissions
        if all(len(TRI[i] & TRI[j]) != 2 for i, j in combinations(holes | {F}, 2))
    ]
    print(
        "cycles",
        len(omissions),
        "meeting every face",
        hits,
        "independent",
        len(candidates),
    )
    assert (len(omissions), hits, len(candidates)) == (66, 50, 11)
    minimal = {a for a in candidates if not any(b < a for b in candidates)}
    assert minimal == {frozenset((i,)) for i in (4, 5, 7, 9, 10, 12, 14, 15)}
    print("all independent omission sets", sorted(sorted(a) for a in candidates))
    states = []
    for i, r in enumerate(data):
        g, faces = replay(r)
        if i < 2:
            check_local(r, g)
            assert direct(g, faces) == r["polynomial"] and len(r["rounds"]) == 1
        else:
            L, minimum = grouped(g, faces, omissions)
            assert L == list(map(tuple, r["blocked"]))
            assert minimum == (None if i in (2, 3) else 3)
            assert len(r["rounds"]) == (2 if i < 5 else 1)
            if i < 5:
                states.append(g)
            else:
                assert g.points == states[2].points
    for k, g in enumerate(states):
        assert g.points == dict(enumerate(table(k - 1)))
    assert len(states) == 3
    assert all(len(g.points) == 28 for g in states)
    assert all(
        g.points[i] == states[0].points[i] for g in states for i in range(28) if i != 13
    )
    assert [g.points[13][0] for g in states] == [5434447723480200 + i for i in range(3)]
    assert all(g.points[13][1:] == states[0].points[13][1:] for g in states)
    tested = 0
    for t in combinations(range(28), 4):
        a, b, c = [g.det(*t) for g in states]
        if t == CHANGES:
            assert (a, b, c) == (2611012499080, 0, -2611012499080)
        else:
            assert a * b > 0 and b * c > 0
        tested += 1
    assert tested == comb(28, 4)
    print("coordinates and signs checked", tested)


if __name__ == "__main__":
    main()
