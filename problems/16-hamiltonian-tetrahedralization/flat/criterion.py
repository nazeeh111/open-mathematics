"""Exact rigidity criterion for four true triangular facets (no perturbation).

Run on JSON with vertices and four marks as zero-based lists.
An optional simplicial tree mesh may be supplied under cells. For rational
coordinates use strings such as "2/3". The mark order is immaterial.
"""

import argparse
import json
import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "sections"))
from geometry import det, facets, outer, points, sign
from tree_mesh import optimal


def order(pair, other):
    return tuple(sorted((tuple(sorted(pair)), tuple(sorted(other)))))


def along_segment(P, start, finish, a, b, c):
    """Segment–closed triangle, for distinct labels with start, finish off abc."""
    if det(P, a, b, c, start) * det(P, a, b, c, finish) >= 0:
        return False
    u = [det(P, start, finish, i, j) for i, j in ((a, b), (b, c), (c, a))]
    return min(u) >= 0 or max(u) <= 0


def separating_direction(P, one, two):
    """Strict separation of triangles whose combined vertices span space."""

    def vec(a, b):
        return tuple(x - y for x, y in zip(P[a], P[b]))

    def cross(a, b):
        return tuple(a[i - 2] * b[i - 1] - a[i - 1] * b[i - 2] for i in range(3))

    def directions():
        for a, b, c in (one, two):
            yield cross(vec(a, b), vec(a, c))
        for i, j in combinations(one, 2):
            for k, l in combinations(two, 2):
                yield cross(vec(i, j), vec(k, l))

    for d in directions():
        h = {v: sum(x * y for x, y in zip(P[v], d)) for v in one + two}
        left, right = [h[x] for x in one], [h[y] for y in two]
        if min(left) > max(right) or min(right) > max(left):
            return True
    return False


def fan_pair(P, T, e, f, wall):
    if not all(e <= c or f <= c for c in T):
        return False
    if e.isdisjoint(f):
        J = e | f
        if J not in T:
            return False
        left = set.union(*[set(t) for t in T if e <= t]) - J
        right = set.union(*[set(t) for t in T if f <= t]) - J
        return not any(
            separating_direction(P, (*e, v), (*f, u))
            and not (wall and any(u in g and v in g for g in wall))
            for u in left
            for v in right
        )

    (p,) = e & f
    (x,) = e - f
    (y,) = f - e
    if any(e | f <= c for c in T):
        return False
    (shared,) = [
        (c & d) - {p} for c in T for d in T if e <= c and f <= d and len(c & d) == 3
    ]
    a, b = shared
    if wall and any(tuple(sorted((a, b, i))) not in wall for i in (x, y)):
        return False
    for first, last in ((a, b), (b, a)):
        if any(e <= c and first in c and last not in c for c in T) and any(
            f <= d and last in d and first not in d for d in T
        ):
            return False
    return all(
        along_segment(P, x, y, a, b, w) for w in set(range(len(P))) - {a, b, x, y}
    )


def rim_path(fan, poles):
    sides = [c - poles for c in fan]
    v = set().union(*sides)
    ends = [x for x in v if sum(x in e for e in sides) == 1]
    assert len(ends) == 2
    path = [ends[0]]
    while sides:
        (edge,) = [e for e in sides if path[-1] in e]
        sides.remove(edge)
        (tip,) = edge - {path[-1]}
        path.append(tip)
    return path


def one_tip(P, a, b, rim, i, j, u):
    m = len(rim) - 1
    if j < i:
        i, j, rim = m - 1 - i, m - 1 - j, rim[::-1]
    if i > 1 or j != m - 1 or j - i > 2:
        return False
    base = det(P, a, b, rim[0], rim[1])
    return all(base * det(P, b, rim[k], rim[k + 2], u) >= 0 for k in range(i + 1))


def flat_pair(P, T, marks):
    poles = {frozenset(e) for t in T for e in combinations(t, 2)}
    for edge in poles:
        fan = [t for t in T if edge <= t]
        if len(fan) < max(3, len(T) - 2):
            continue
        W = rim_path(fan, edge)
        if any(det(P, *W[:3], v) for v in W[3:]):
            continue
        a, b = edge
        m = len(fan)

        def pair(u, v):
            return tuple(sorted(u)), tuple(sorted(v))

        # Opposite pole centers at a bare three-cell fan.
        if len(T) == m == 3:
            for r, s in [(a, b), (b, a)]:
                L = pair({a, b, W[0]}, {r, W[0], W[1]})
                R = pair({a, b, W[3]}, {s, W[2], W[3]})
                if set(L + R) == marks:
                    return "crossed poles", order(L, R)

        sides = [frozenset(W[i : i + 2]) for i in range(m)]
        contact = {
            (i, x): tuple(sorted(e | {x})) for i, e in enumerate(sides) for x in edge
        }
        # Discover attachments only on the original rim. A tip cannot own a second tip.
        attachments = contact.copy()
        tips = []
        for t in T:
            if edge <= t:
                continue
            site = [k for k, f in attachments.items() if set(f) <= t]
            if len(site) != 1:
                break
            i, x = site[0]
            (u,) = t - set(attachments[i, x])
            if u in W or u in edge:
                break
            tips.append((i, x, u))
            contact[i, x] = tuple(sorted(sides[i] | {u}))
        if len(tips) != len(T) - m:
            continue
        labels = [i for i in range(m) if {contact[i, a], contact[i, b]} <= marks]
        if len(labels) != 2:
            continue
        i, j = labels
        if not all(
            k in labels and one_tip(P, x, a + b - x, W, k, i + j - k, u)
            for k, x, u in tips
        ):
            continue
        if len(tips) == 2 and tips[0][0] != tips[1][0]:
            (_, x, u), (_, y, v) = tips
            assert m == 3
            if x != y or det(P, W[0], W[3], u, v) or det(P, W[1], W[2], u, v):
                continue
        return "planar rim", order(
            (contact[i, a], contact[i, b]), (contact[j, a], contact[j, b])
        )
    return None


def hinges(P, wall, marks):
    for p in range(len(P)):
        opposite = [set(f) for f in wall if p not in f]
        if len(opposite) != 2:
            continue
        U, V = opposite
        hinge = U & V
        if len(hinge) != 2:
            continue
        pairs = [
            sorted(
                f
                for f in marks
                if p in f and set(f) <= base | {p} and len(set(f) & hinge) == 1
            )
            for base in opposite
        ]
        if all(len(fs) == 2 and hinge <= set().union(*fs) for fs in pairs):
            return "two base polygons", order(*pairs)
    return None


def classify(P, cells, marks, validate=True):
    """Return the rigid type and pairing, or None if two or more are attainable.

    For full-dimensional convex inputs on at least five vertices with a tree
    mesh and four true triangular facets. validate=False is the fast path for
    already checked simplicial tree meshes used in comparison tests.
    """
    marks = {tuple(sorted(f)) for f in marks}
    proper = None
    simplicial = True
    if validate:
        n = len(P)
        assert n >= 5 and len(set(map(tuple, P))) == n
        proper = facets(P)
        assert len(marks) == 4 and marks <= proper
        assert all(len(f) < n for f in proper)
        assert all(sum(i in f for f in proper) >= 3 for i in range(n))
        simplicial = all(len(f) == 3 for f in proper)
        if not cells or not simplicial:
            cells = optimal(P, proper, marks)
            if cells is None:
                raise ValueError("no tree mesh")
        assert len(cells) == n - 3
        q = [tuple(sorted(t)) for t in cells]
        assert len(set(q)) == len(q)
        assert all(len(t) == 4 for t in q)
        assert set().union(*q) == set(range(n))
        chi = {c: sign(det(P, *c)) for c in q}
        assert all(chi.values())
        B = outer(q, chi)
        assert len(B) == 2 * n - 4
        assert all(any(set(f) <= set(g) for g in proper) for f in B)
        if simplicial:
            assert set(B) == proper
            assert all(
                sign(det(P, *f, i)) == -d
                for f, d in B.items()
                for i in range(n)
                if i not in f
            )
        else:
            result = hinges(P, proper, marks)
            if result:
                return result
    T = [frozenset(t) for t in cells]
    A, B, C, D = sorted(marks)
    for u, v in [((A, B), (C, D)), ((A, C), (B, D)), ((A, D), (B, C))]:
        e, f = (set(p) & set(q) for p, q in (u, v))
        if len(e) == len(f) == 2 and fan_pair(P, T, e, f, proper):
            return ("meeting axes" if e & f else "disjoint axes"), order(u, v)
    return flat_pair(P, T, marks) if simplicial else None


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    obj = json.loads(args.file.read_text())
    result = classify(points(obj["vertices"]), obj.get("cells"), obj["marks"])
    print(json.dumps({"rigid": bool(result), "classification": result}))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("enable assertions")
    main()
