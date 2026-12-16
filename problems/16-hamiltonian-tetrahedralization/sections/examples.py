"""Realize all four exterior paths and check the assembled cycles and paths."""

import json
import sys
from pathlib import Path

from geometry import HERE, det, facets, initial, pattern, route
from obstruction import BRANCH, WITNESS, augmented, cycle

sys.path.insert(0, str(HERE.parent / "covers"))
from verify import check


def attachments(B):
    # z is the core centroid. At the midpoint m of the designated edge add
    # m+(m-z)/4, clearing all denominators by a factor of 16.
    P = [tuple(16*v for v in p) for p in WITNESS]
    for i, c in enumerate(B):
        P.append(tuple(10*(a+b)-13893 for a, b in zip(WITNESS[i+4], WITNESS[c])))
    surf = facets(P[:8])
    for i, pair in enumerate(pattern(B)):
        old = facets(P[:8+i])
        visible = {f for f in old if any(
            det(P, *f, j)*det(P, *f, 8+i) < 0 for j in range(8+i))}
        assert visible == set(pair) and visible <= surf
        assert len(facets(P[:9+i])) == 14 + 2*i
        F = [j for j in range(4) if j != i]
        assert {j for j in range(12) if det(P, *F, j)*det(P, *F, i) < 0} == {4+i, 8+i}
    return P


def common(a, b):
    f = sorted(set(a) & set(b))
    assert len(f) == 3
    return f


def insert(steps, B):
    """Substitute the two real exterior tetrahedra for each arc symbol."""
    parts = pattern(B)
    out = []
    for j, x in enumerate(steps):
        if isinstance(x, tuple):
            out.append(x)
        else:
            pair = parts[x]
            if not set(pair[0]) <= set(steps[j-1]):
                pair = pair[::-1]
            assert set(pair[0]) <= set(steps[j-1])
            assert set(pair[1]) <= set(steps[(j+1) % len(steps)])
            out.extend(f + (8+x,) for f in pair)
    return out


def verify(P, order):
    assert len(order) == len(set(order))
    transitions = [common(a, b) for a, b in zip(order, order[1:]+order[:1])]
    result = check({"vertices": P}, {"cells": order, "selected": transitions})
    assert result["cycles"] == [len(order)]
    return result["volume6"]


def create():
    B = BRANCH
    P = attachments(B)
    assert route(P[:8], B) is None
    # Join A,B,C about the central cell. Leave the fourth cycle intact.
    steps = route(P[:7], B[:3])
    big = insert(steps, B)
    small = [initial(4)[4]] + [f+(11,) for f in pattern(B)[3]]
    assert len(small) == 3
    for a in (big, small):
        for x, y in zip(a, a[1:]+a[:1]):
            common(x, y)
    j, = [i for i, t in enumerate(big) if {0, 1, 2} <= set(t)]
    path = big[j+1:] + big[:j+1] + small
    for a, b in zip(path, path[1:]):
        common(a, b)
    used = [common(x, y) for L in (big, small) for x, y in zip(L, L[1:]+L[:1])]
    rep = check({"vertices": P}, {"cells": path, "selected": used})
    assert sorted(rep["cycles"]) == [3, len(big)]
    # An unrestricted common-apex cycle is also available.
    cells = sorted(tuple(sorted(f+(4,))) for f in facets(P) if 4 not in f)
    g = augmented(cells, [])
    assert cycle(g)
    def go(cur, left):
        if not left:
            return cur if 0 in g[cur[-1]] else None
        for v in sorted(g[cur[-1]] & left):
            w = go(cur+[v], left-{v})
            if w:
                return w
    order = [cells[i] for i in go([0], set(range(1, len(cells))))]
    vol = verify(P, order)
    assert rep["volume6"] == vol
    print("Twelve vertices, retained-exterior path and unrestricted cycle",
          len(path), len(order), "volume6", vol)
    yield "twelve", {"vertices": P, "retained_path": path, "cycle": order}

    # Change the last exterior attachment. Add a vertex beyond 128 in plane 248.
    B = (1, 0, 0, 0)
    R = attachments(B)
    Q = [tuple(32*v for v in p) for p in R]
    Q.append(tuple(17*(x+y)-2*z for x, y, z in zip(R[2], R[8], R[4])))
    surf = facets(Q)
    assert [f for f in surf if len(f) != 3] == [(2, 4, 8, 12)]
    steps = route(Q[:8], B)
    order = insert(steps, B)
    # Attach 128(12), switching 28 to 4(12) in the supporting quadrilateral.
    i = order.index((1, 2, 4, 8))
    chain = [(1, 2, 4, 12), (1, 4, 8, 12)]
    if 8 in order[i-1]:
        chain.reverse()
    order[i:i+1] = chain
    vol = verify(Q, order)
    print("Thirteen vertices with a quadrilateral, assembled cycle",
          len(order), "volume6", vol)
    yield "thirteen", {"vertices": Q, "cycle": order}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run with assertions enabled")
    for name, obj in create():
        f = HERE / (name + ".json")
        if sys.argv[1:] == ["--write"]:
            f.write_text(json.dumps(obj, separators=(",", ":")) + "\n")
        assert json.loads(f.read_text()) == json.loads(json.dumps(obj))
