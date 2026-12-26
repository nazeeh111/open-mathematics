"""Verify the paper's six-port disk, signs, path systems and complete cycle."""

from collections import defaultdict
from itertools import combinations

from disk import Disk, Puncture, sides
from solid import check_solid, rows_at_origin
from test_disk import check, paths, verify_link

# Rows (X,Y,h), labels 0 through 8. The pole 9 is the origin.
Q = [
    (-1, 130, 411),
    (0, 124, 383),
    (147, 0, 513),
    (0, 147, 513),
    (-56, -9, 206),
    (21, 27, 1),
    (55, 21, 129),
    (-118, -88, 513),
    (-73, -37, 246),
]
pole = 9
F = [
    (0, 1, 2),
    (0, 3, 4),
    (0, 4, 1),
    (1, 4, 5),
    (1, 5, 6),
    (1, 6, 2),
    (3, 8, 4),
    (4, 8, 5),
    (5, 8, 7),
    (5, 7, 6),
]
rim = (0, 3, 8, 7, 6, 2)
R = sides(rim)
cycle = "0123 0135 1356 3569 0359 0589 0158 1458 0148 0348 0389 3789 5789 5679 2679 2369 1236"
faces = "012 014 023 034 126 145 156 239 267 279 348 378 379 458 567 578"


def area(i, j, k):
    x, y, _ = Q[i]
    u, v, _ = Q[j]
    w, z, _ = Q[k]
    return (u - x) * (z - y) - (v - y) * (w - x)


def det(i, j, k, l):
    # The row for the pole is (0,0,0,1) in (1,X,Y,h) order.
    if l == pole:
        return area(i, j, k)
    if k == pole:
        return -area(i, j, l)
    if j == pole:
        return area(i, k, l)
    if i == pole:
        return -area(j, k, l)
    return (
        (Q[l][2] - Q[i][2]) * area(i, j, k)
        - (Q[k][2] - Q[i][2]) * area(i, j, l)
        + (Q[j][2] - Q[i][2]) * area(i, k, l)
    )


def verify_geometry():
    assert all(q[2] > 0 for q in Q)
    V = set(range(10))
    assert all(det(*c) != 0 for c in combinations(sorted(V), 4))
    exposed = {
        f
        for f in combinations(sorted(V), 3)
        if len({det(*f, t) > 0 for t in V - set(f)}) == 1
    }
    assert exposed == {tuple(map(int, t)) for t in faces.split()}
    assert set().union(*(set(t) for t in exposed)) == V
    for t in F:
        assert area(*t) > 0 and tuple(sorted(t)) in exposed
    # Only the listed vertices can enter the angular sectors.
    for ring, pool, allow in [
        (rim, range(9), {3: [4], 7: [5], 2: [1]}),
        ((0, 4, 8, 5, 6, 1), (0, 1, 4, 5, 6, 8), {0: [], 8: [], 6: []}),
    ]:
        for u, expected in allow.items():
            i = ring.index(u)
            a, b = ring[i - 1], ring[(i + 1) % len(ring)]
            assert area(a, u, b) > 0
            fits = [v for v in pool if area(a, u, v) > 0 and area(u, b, v) > 0]
            assert fits == expected
            print("corner", u, "determinant", area(a, u, b), "other candidates", fits)

    C = [tuple(map(int, w)) for w in cycle.split()]
    assert len(C) == len(set(C)) == 17
    chain = defaultdict(list)
    for t in C:
        assert len(set(t)) == 4 and set(t) <= V and det(*t)
        for f in combinations(t, 3):
            (tip,) = set(t) - set(f)
            chain[f].append(det(*f, tip))
    assert all(len(a) == 1 or len(a) == 2 and a[0] * a[1] < 0 for a in chain.values())
    assert {f for f, a in chain.items() if len(a) == 1} == exposed
    assert all(len(set(a) & set(b)) == 3 for a, b in zip(C, C[1:] + C[:1]))
    assert check_solid(rows_at_origin(dict(enumerate(Q)), pole), C) == set(
        map(frozenset, exposed)
    )
    kept = [i for i, e in enumerate(R) if e + (9,) in chain]
    assert kept == [0, 1, 2, 3, 4]
    print("cycle", len(C), "cells, retained ports", kept)


def matchings(ports):
    if not ports:
        yield ()
        return
    i, *later = ports
    for j in later:
        for p in matchings([k for k in later if k != j]):
            yield ((i, j),) + p


def requested(p):
    return [(R[i], R[j]) for i, j in p]


def read_mates(forms):
    return [tuple(tuple(map(int, q)) for q in s.split("/")) for s in forms.split()]


def verify_contacts():
    M = requested(((0, 1), (2, 3), (4, 5)))
    D = Disk(F, M)
    assert D.tight() is None and D.feasible()
    assert D.rim == rim and all(s == "optional" for s in D.status().values())
    result = check(F, M)
    print("one request", dict(result))
    possible = defaultdict(list)
    for e in D.inner:
        A = Puncture(D, e)
        for j in range(3):
            answer = A.via(j)
            if answer is not None:
                assert verify_link(F, M, answer)[e] == j
                possible[e].append(j)
    assert len(possible) == len(D.inner) == 12
    print("possible path indices by side", dict(possible))

    allM = list(matchings(range(6)))
    hit = {}
    for p in allM:
        for L in paths(F, requested(p)):
            verify_link(F, requested(p), L)
            if sum(map(len, L)) == len(F):
                assert p not in hit
                hit[p] = L
    assert sorted(hit) == read_mates("01/25/34 03/12/45 05/14/23")
    bad = [p for p in allM if all(set(p) & set(q) for q in hit)]
    assert bad == read_mates("01/23/45 03/14/25 05/12/34")
    print("spanning internal matchings", sorted(hit))
    print("incompatible exterior matchings", bad)


if __name__ == "__main__":
    verify_geometry()
    verify_contacts()
