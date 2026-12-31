"""Ordinary flip costs for one four-cell star and one opposing cell.

Run with Python 3.10+ and assertions enabled. The symbolic search only uses
seven labels. The coordinate replay uses the independent circuit checker.
"""
from independent import Hull, affine, cells, combinations, passage, path, single, unit, vec, X
from positive import change, flips
assert __debug__

initial = frozenset(X + cells("qpab"))
forbidden = [cells(pair) for pair in ("pxa bd", "pxc bd", "pxd ac", "pxa qd")]


def transitions(mesh, ties):
    """Superset of possible moves when neither two-move test holds."""
    for k in (2, 3):
        for group in combinations(mesh, k):
            support = frozenset.union(*group)
            if len(support) != 5:
                continue
            old = frozenset.intersection(*group)
            new = support - old
            if (old, new) in forbidden:
                continue
            rest = mesh.difference(group)
            if any(old <= t or new <= t for t in rest):
                continue
            target = rest | {support - {v} for v in old}
            if ties:
                edges = {frozenset(e) for t in target for e in combinations(t, 2)}
                if set(cells("ac qx")) <= edges or set(cells("qd px")) <= edges:
                    continue
            yield target


def lower(ties):
    sizes = []
    visited = set()
    layer = {initial}
    seam = frozenset("pab")
    for depth in range(4 if ties else 3):
        sizes.append(len(layer))
        for mesh in layer:
            assert not passage(tuple(mesh), single)
        if depth == 3:
            assert sum(not any(seam <= t for t in m) for m in layer) == 1
        visited.update(layer)
        if depth < 2 + int(ties):
            layer = {n for m in layer for n in transitions(m, ties)} - visited
    assert sizes == ([1, 2, 3, 4] if ties else [1, 2, 3])
    print("Formal search, both ties" if ties else "Formal search, no shortcut", sizes)


def replay(y, change_d=False):
    # q's second coordinate before normalization is y. The four unit rows
    # are those of the nine-vertex example. A separate d realizes the
    # two-move shortcut across pxc.
    p, a, c, x = unit
    b = (-1, 1, 1, -1)
    q = (0, y, 7, -10)
    d = (50, -9 if change_d else -20, -4, 10)
    e = (100, -12, -5, 10) if change_d else vec((100, p), (100, d), (-1, a), (-1, b))
    f = vec((100, q), (100, b), (-1, a), (-1, p))
    H = Hull(affine(dict(p=p, a=a, b=b, c=c, d=d, x=x, q=q, e=e, f=f),
                    (2, 2, 20, 15)))
    left = cells("pbce pcde pade" if change_d else "pbcd pbde pade")
    right = cells("pbqf abqf")
    outside = left + right
    M = tuple(initial)
    H.verify(M + outside)
    assert all(not {"p", v} <= facet for v in "xc" for facet in H.facets)
    assert all(any(set(edge) <= face for face in H.facets)
               for edge in ("pa", "pb", "ab"))
    assert frozenset("pab") in H.block[frozenset("qx")]
    assert frozenset("pxb") in H.block[frozenset("ac")]
    assert frozenset("ac") in H.block[frozenset("qx")]
    start = [("pxab qpab", "pqax pqbx qabx")]
    if change_d:
        steps = start + [("pxbc pxcd", "pbcd xbcd pxbd")]
        first = "pbcd xbcd pxbd pqbx"
        second = "pxda pqax qabx"
    elif y == 38:
        steps = start + [("pqax pxda", "pqdx pdaq qdax")]
        first = "pxbc pxcd pqdx pqbx"
        second = "pdaq qdax qabx"
    elif y == 22:
        steps = start + [("pqbx pxbc", "pbcq pqcx qbcx"),
                         ("pqcx pxcd", "pqdx pqdc qdcx")]
        first = "pbcq"
        second = "pxda pqax pqdx pqdc qdcx qbcx qabx"
    else:
        assert y == 35
        steps = [("pxab pxbc", "pabc pacx abcx"),
                 ("pacx pxcd pxda", "pacd xacd"),
                 ("pabc qpab", "pbcq pacq abcq"),
                 ("pacd pacq", "padq pcdq acdq")]
        first = "pbcq"
        second = "padq pcdq acdq acdx abcx abcq"
    for start, finish in steps:
        N = change(H, M, outside, start, finish)
        assert frozenset(N) in flips(H, M)
        M = N
    order = left + cells(second) + right[::-1] + cells(first)[::-1]
    assert set(order) == set(M + outside)
    path(order, True)
    layer, visited = {initial}, set()
    for _ in steps:
        assert not any(passage(tuple(G), single) for G in layer)
        visited.update(layer)
        layer = {K for G in layer for K in flips(H, G)} - visited
    assert frozenset(M) in layer and passage(M, single)
    print("y =", y, "modified d" if change_d else "original d",
          "minimum", len(steps), "moves,", len(order), "cells in the cycle")


if __name__ == "__main__":
    lower(False)
    lower(True)
    replay(18, True)
    for value in (38, 22, 35):
        replay(value)
