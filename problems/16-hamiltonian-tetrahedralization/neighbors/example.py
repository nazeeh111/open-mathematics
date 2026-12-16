"""An exact nine-vertex obstruction and an extension with all six ports internal.

No hull library or perturbation. Coordinates are homogeneous integer rows.
The oriented search gives a necessary list, then signed circuits independently
test all pairs of tetrahedra in each candidate.
"""

import sys
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations, pairwise
from math import prod
from pathlib import Path

from routes import BASE, HEX, RIM, find, maximal, order, ports

P = [
    (0, 0, 1, 36052), (119, -60, 1, 13880), (310, -250, 1, 26145),
    (200, 0, 1, 1), (960, 420, 1, 42970), (1100, 490, 1, 300001),
    (160, -30, 1, 1), (160, 70, 1, 1), (0, 0, 0, 1), (550, 246, 1, 300001)
]
CYCLE = ["0128", "0168", "0678", "0578", "4578", "2458",
         "2348", "3478", "3678", "2368", "1268"]
ALL = "0123456789"
LOCAL = ALL[:-1]
LINKS = set(ports(RIM))


def sets(labels, k):
    return ("".join(t) for t in combinations(labels, k))


def determinant(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**i * a * determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i, a in enumerate(rows[0]))


@cache
def det(t):
    return determinant([P[int(i)] for i in t])


def verify_hull(labels, path, cyclic):
    assert [q for q in sets(labels, 4) if not det(q)] == ["0478"]
    facets = set()
    for f in sets(labels, 3):
        signs = [det(f+i) for i in labels if i not in f]
        if min(signs) >= 0 or max(signs) <= 0:
            assert all(signs)
            facets.add(f)
    assert len(facets) == 2*len(labels)-4
    assert set("".join(facets)) == set(labels)
    assert {t.replace("8", "") for t in BASE} == {f for f in facets if "6" in f or "7" in f}
    assert len(path) == len(set(path))
    assert set(path) == {order(f+"8") for f in facets if "8" not in f}
    assert all(len(set(a) & set(b)) == 3 for a, b in pairwise(path + path[:int(cyclic)]))
    outside = set(path) - set(BASE)
    for f in LINKS:
        assert sum(set(f) <= set(t) for t in outside) == int(f not in facets)
    return facets


def signed(t):
    for i in t:
        f = t.replace(i, "")
        s = det(f+i)
        assert s
        yield f, 1 if s > 0 else -1


def enumerate_cells():
    """One slot per oriented face. Branch at an outstanding slot."""
    cells = [t for t in sets(LOCAL, 4) if det(t)]
    assert len(cells) == 125
    slots = {t: list(signed(t)) for t in cells}
    incident = defaultdict(list)
    for t in cells:
        for key in slots[t]:
            incident[key].append(t)
    shell = Counter()
    for t in BASE:
        for f, side in slots[t]:
            shell[f] += side
    pending = {f: v for f, v in shell.items() if v}
    assert set(pending) == LINKS | {t[:-1] for t in BASE}

    def grow(state, taken):
        need = [(f, s) for f, s in state.items() if s]
        if not need:
            yield tuple(sorted(taken))
            return

        def possible(key):
            return [t for t in incident[key] if
                    all(state.get(f, s) == s for f, s in slots[t])]

        for t in min(map(possible, need), key=len):
            after = state.copy()
            for f, s in slots[t]:
                after[f] = 0 if f in state else -s
            yield from grow(after, [*taken, t])

    return sorted(grow(pending, []))


def circuits():
    """Positive and negative supports of minimal affine dependencies.

    Cofactors on five rows also give the sole four-label circuit by adding
    a fifth row outside its plane. All homogeneous denominators are positive.
    """
    out = set()
    for z in sets(LOCAL, 5):
        c = {v: (-1)**i * det(z.replace(v, "")) for i, v in enumerate(z)}
        assert any(c.values())
        assert all(sum(c[v] * P[int(v)][j] for v in z) == 0 for j in range(4))
        a = "".join(v for v in z if c[v] > 0)
        b = "".join(v for v in z if c[v] < 0)
        assert min(len(a), len(b)) >= 2
        out.add(tuple(sorted((a, b))))
    return [(set(a), set(b)) for a, b in out]


def verify_spatial(meshes):
    def size(mesh):
        return sum(Fraction(abs(det(t)), prod(P[int(i)][3] for i in t)) for t in mesh)

    total = size(BASE)
    forbidden = circuits()
    assert len(forbidden) == 122
    for mesh in meshes:
        assert size(mesh) == total
        for a, b in combinations(map(set, mesh), 2):
            assert not any((x <= a and y <= b) or (x <= b and y <= a)
                           for x, y in forbidden)


def noncrossing(s):
    if not s:
        yield []
    else:
        yield from noncrossing(s[1:])
        for i in range(1, len(s)):
            for a in noncrossing(s[1:i]):
                for b in noncrossing(s[i+1:]):
                    yield [s[0] + s[i], *a, *b]


def verify():
    small = verify_hull(LOCAL, CYCLE, True)
    large = verify_hull(ALL, ["0589", *CYCLE[3:], *CYCLE[:3]], False)
    assert small - large == {"058"} and large - small == {"059", "089", "589"}
    assert small & LINKS == {"058"} and not large & LINKS
    found = enumerate_cells()
    assert len(found) == len(set(found)) == 18 and BASE in found
    verify_spatial(found)
    keys = {"/".join(w) for w in noncrossing(RIM) if w}
    assert len(keys) == 50
    bad = {s for s in keys if not any(find(t, s) for t in found)}
    assert bad == {"05/23", "15/23", "05/13", "05/14/23", "04/23", "05/24",
                   "01/24", "04/12", "04"}
    hit = {"04", "04/12", "04/23"}
    assert hit <= bad
    assert all(hit.intersection(maximal(T)) for T in HEX)
    print("One flat quadruple 0478. Supports:", len(small), len(large))
    print("Whole cones: 11-cell cycle, 12-cell path. All six ports internal on ten vertices.")
    print("Local meshes by size:", sorted(Counter(map(len, found)).items()))
    print("Missing among 50:", sorted(bad))
    return "".join(" ".join(t)+"\n" for t in found)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    output = Path(__file__).with_name("fillings.txt")
    report = verify()
    if sys.argv[1:] == ["--emit"]:
        output.write_text(report)
    else:
        assert not sys.argv[1:] and output.read_text() == report
