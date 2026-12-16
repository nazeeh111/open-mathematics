"""Exact spatial replay of the star obstructions and the whole-hull cycles.

Run from any directory with Python 3.10 or newer. Use no optimization (-O).
The spatial search starts with ALL nondegenerate tetrahedra on the local
vertices. It makes no restriction using the proposed polygon triangulation.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import prod
from pathlib import Path
import json
import re

from spine import side, solver, templates, triangulations

ROOT = Path(__file__).resolve().parent
REQUESTS = ("01/23", "05/13", "04/23", "05/12", "12/34", "01/45")


def parse(name):
    return tuple(tuple(map(int, s)) for s in name.split("/"))


def det(rows):
    if len(rows) == 1:
        return rows[0][0]
    return sum((-1)**j * x * det([row[:j]+row[j+1:] for row in rows[1:]])
               for j, x in enumerate(rows[0]))


def check(filename):
    data = json.loads((ROOT / filename).read_text())
    m, x, p = (data[k] for k in ("m", "x", "p"))
    P = data["vertices"]
    assert m == x and p == m+4 and len(P) == p+1
    assert all(len(row) == 4 and all(type(a) is int for a in row) and row[-1] > 0
               for row in P)
    indices = tuple(range(len(P)))
    local = (*range(m+1), p)

    @cache
    def signed(t):
        return det([P[i] for i in t])

    def volume(t):
        return Fraction(abs(signed(tuple(sorted(t)))), prod(P[i][-1] for i in t))

    # Recover facets directly from their supporting planes. No input hull list.
    flats = [q for q in combinations(indices, 4) if not signed(q)]
    assert flats == ([(1, 4, x, p)] if m == 6 else [])
    faces = set()
    for f in combinations(indices, 3):
        z = [signed((*f, i)) for i in indices if i not in f]
        if max(z) <= 0 or min(z) >= 0:
            assert all(z)
            faces.add(frozenset(f))
    assert len(faces) == 2*len(P)-4 and set.union(set(), *faces) == set(indices)
    assert {f for f in faces if x in f} == {side(m, i) | {x} for i in range(m)}
    assert {f-{p} for f in faces if p in f} == set(map(frozenset,
        combinations(range(m+1, m+4), 2)))
    ports = [side(m, i) | {p} for i in range(m)]
    star = [f | {x} for f in ports]
    cone = [frozenset(t) for t in data["cone_cycle"]]
    assert len(set(cone)) == len(cone)
    assert set(cone) == {f | {p} for f in faces if p not in f}
    assert all(volume(t) > 0 for t in cone)
    assert all(len(v & w) == 3 for v, w in zip(cone, cone[1:]+cone[:1]))
    outside = set(cone) - set(star)
    assert all(sum(f <= t for t in outside) == 1 for f in ports)

    def sides(t):
        for i in sorted(t):
            f = t - {i}
            d = signed((*sorted(f), i))
            assert d
            yield f, 1 if d > 0 else -1

    # A pending face requires an owner on a particular side. Zero marks
    # faces already closed (including the prescribed exterior faces).
    start = Counter()
    for t in star:
        for f, s in sides(t):
            start[f] += s
    start = {f: s for f, s in start.items() if s}
    assert set(start) == set(ports) | {f for f in faces if x in f}
    total = sum(map(volume, star))
    cells = list(map(frozenset, (t for t in combinations(local, 4) if signed(t))))
    vol = {t: volume(t) for t in cells}
    slots = {t: list(sides(t)) for t in cells}
    by = defaultdict(list)
    for t in cells:
        for entry in slots[t]:
            by[entry].append(t)

    def spatial(pending, room, chosen):
        def candidate(t):
            return vol[t] <= room and all(pending.get(f, s) == s for f, s in slots[t])
        todo = [k for k in pending.items() if k[1]]
        if not todo:
            if not room:
                yield chosen
            return
        best = None
        for key in todo:
            possible = [t for t in by[key] if candidate(t)]
            if not possible:
                return
            if best is None or len(possible) < len(best):
                best = possible
        for t in best:
            after = pending.copy()
            for f, s in slots[t]:
                after[f] = 0 if f in pending else -s
            yield from spatial(after, room-vol[t], chosen | {t})

    found = list(spatial(start, total, frozenset()))
    assert len(set(found)) == len(found) == (5 if m == 6 else 7)

    # This projection is the z=1 normalization of the p-rays, scaled
    # farther than the pictured vertices. Recover the unique triangulation.
    assert P[p] == [0, 0, 0, 1] and P[x] == [0, 0, 1, 1]
    assert all(P[i][2] == 1 for i in range(p))

    def turn(i, j, k):
        return det([P[a][:3] for a in (i, j, k)])

    assert all(turn(i, (i+1) % m, x) > 0 for i in range(m))
    (T,) = (t for t in triangulations(0, m-1) if
            all(turn(*sorted(f)) > 0 for f in t))
    root = []
    for i, f in enumerate(T):
        a, b, c = sorted(f)
        if min(turn(a, b, x), turn(b, c, x), turn(c, a, x)) >= 0:
            root.append(i)
    assert [set(T[i]) for i in root] == ([{1, 4, 5}, {1, 2, 4}] if m == 6
                                         else [{1, 2, 3}])
    expected = {frozenset(t) for t in templates(m, T, root)}
    compact = [tuple(frozenset(m+1 if v == p else v for v in t)
                     for t in mesh) for mesh in found]
    assert {frozenset(c) for c in compact} == expected
    # Compare exactly to the masks in the Lean search.
    lean = (ROOT.parent / "lean" / "StarRoutes.lean").read_text()
    key = "sixFillings" if m == 6 else "sevenFillings"
    block = re.search(r"def " + key + r" : List Cells := (\[.*?\]\])",
                      lean, flags=re.S).group(1)
    masks = {frozenset(sum(1 << j for j in v) for v in c) for c in expected}
    assert masks == {frozenset(r) for r in json.loads(block)}
    solve = [solver(m, c) for c in compact]
    print(f"{filename}: {len(faces)} true facets, {len(flats)} flat quadruples, "
          f"{len(cells)} tetrahedra tested, {len(found)} local fillings")
    print(f"  whole cone cycle has {len(cone)} cells")
    if m == 7:
        missing = [pair for pair in combinations(range(m), 2)
                   if all(f((pair,)) is None for f in solve)]
        assert missing == [(0, 2)]
        print("  sole excluded pair:", missing[0])
    else:
        assert all(f(parse(q)) is None for q in REQUESTS for f in solve)
        assert all(any(f((pair,)) is not None for f in solve)
                   for pair in combinations(range(m), 2))
        table = []
        for t in triangulations(0, m-1):
            find = solver(m, [f | {m+1} for f in t])
            first = next(q for q in REQUESTS if find(parse(q)) is not None)
            row = " ".join("".join(map(str, sorted(f))) for f in t)
            table.append((row, first))
        assert len(table) == 14
        for row, first in table:
            print(" ", row, first)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions must be enabled")
    for name in ("six.json", "seven.json"):
        check(name)
