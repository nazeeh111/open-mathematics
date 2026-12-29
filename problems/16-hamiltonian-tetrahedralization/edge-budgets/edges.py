"""Additional checks for the corollary on interior edges. Standard library."""
from itertools import combinations
from graft import (
    UP, LOW, change, full, optimum, paths, rows, shifted, triangles,
)
from regular import verify


def pair(i, j):
    return (i, j) if i < j else (j, i)


def pairs(vertices):
    return set(combinations(sorted(vertices), 2))


def group(j):
    off = 36*j
    labels = set(range(off, off+37))
    ends = {off, off+36}
    faces = [shifted(t, off+9*b) for b in range(4) for t in UP+LOW]
    faces += [shifted(t, off) for t in ((0, 9, 18), (18, 27, 36), (0, 18, 36))]
    assert len(set(faces)) == 55
    return labels, ends, labels-ends, faces


def one_block():
    sides = {e for t in UP+LOW for e in pairs(t)}
    for x in range(10):
        larger = sorted(y for i, y in sides if i == x)
        assert pairs(larger) & sides == set(zip(larger, larger[1:]))


def test_incidence(k, flat):
    boundary = triangles(k)
    cofacial = {e for t in boundary for e in pairs(t)}
    if flat:
        cofacial |= pairs(range(0, 36*k+1, 36))
    sites = set(range(36*k+1))
    groups = [group(j) for j in range(k)]
    for labels, ends, private, faces in groups:
        assert set(faces) <= set(boundary)
        assert all(pair(i, j) not in cofacial for i in private for j in sites-labels)
        assert all(pairs(u) - cofacial for u in combinations(sorted(labels)[::9], 4))
        for f in faces:
            assert set(f) & private
            if len(set(f) & private) == 1:
                assert ends <= set(f)
            for q in labels-set(f):
                assert pairs((*f, q)) - cofacial

    # Check all private-private choices and the alternative at a distant end.
    for (A, E, I, _), (B, F, J, _) in combinations(groups, 2):
        assert len(A & B) <= 1
        assert E-B and F-A
        for i in I:
            for j in J:
                assert pair(i, j) not in cofacial
                assert all(pair(z, j) not in cofacial for z in E-B)
                assert all(pair(z, i) not in cofacial for z in F-A)
    return cofacial


def test(k, flat):
    cofacial = test_incidence(k, flat)

    def interior(cells):
        return {e for t in cells for e in pairs(t) if min(e) >= 0} - cofacial

    P = rows(k, flat)
    initial = full(k)
    assert not interior(initial)
    moves = verify(k, flat, P)
    added = set()
    for C, D in moves:
        e = pair(next(iter(set(C)-set(D))), next(iter(set(D)-set(C))))
        assert e[0] >= 0 and e not in cofacial and e not in added
        before = pairs(C) | pairs(D)
        after = {f for t in change(P, C, D) for f in pairs(t)}
        assert after == before | {e}
        added.add(e)

    counts = []
    for t in range(k-1):
        cover, changes = paths(P, k, t)
        assert len(changes) == t and len(cover) == optimum(k, t)
        counted = interior(c for path in cover for c in path)
        assert len(counted) == t and counted <= added
        counts.append(len(counted))
    print("groups", k, "flat", flat, "interior edges at each budget", counts,
          flush=True)


if __name__ == "__main__":
    one_block()
    for size in (4, 5, 7, 8):
        for polygonal in (False, True):
            test(size, polygonal)
