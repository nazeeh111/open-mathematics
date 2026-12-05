"""A regular Hamiltonian mesh with two interior tip spokes and no Hamiltonian descent."""

import sys
from collections import Counter
from itertools import combinations
from pathlib import Path
from runpy import run_path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
geo = run_path(str(ROOT / "two-plane-join.py"))
enum = geo["oracle"]
points = [
    (-8, 0, 0),
    (8, 0, 0),
    (0, 2, 10),
    (0, 10, 0),
    (0, 2, -10),
    (-3, 4, 3),
    (-4, 4, -4),
    (5, 0, -5),
    (-1, 1, 6),
]
tip = 8
heights = (0, 0, 0, 0, 0, 4, 4, 4, -1)


def named(*cells):
    return [tuple(map(int, s)) for s in cells]


fixed = frozenset(named("0235", "0346", "0147", "1347"))
local_two = frozenset(named("0123", "0134"))
local_three = frozenset(named("0124", "0234", "1234"))
host = named("0346", "0348", "0148", "0147", "1347", "1348", "1238", "0238", "0235")
repair = named("0146", "0147", "1347", "1346", "0136", "0123", "0235")


def hull(labels, vertices=points):
    return {
        frozenset(labels[i] for i in f)
        for f in geo["supports"]([vertices[i] for i in labels])
    }


def tilings(count, vertices=points):
    tets, compat, interior, inc = enum["complex_data"](vertices[:count])
    return {
        frozenset(tets[i] for i in row)
        for row in enum["triangulations"](compat, interior, inc)
    }


def volume(labels, vertices=points):
    return enum["orient"](*(vertices[i] for i in labels))


def gap(t, k, vertices=points, h=heights):
    d = volume(t, vertices)
    return (1 if d > 0 else -1) * (
        d * h[k]
        - sum(
            h[v] * volume(t[:j] + (k,) + t[j + 1 :], vertices) for j, v in enumerate(t)
        )
    )


def cycle_example():
    vertices = points[:5] + [(-5, 5, -1), (5, 0, -5), (-1, 1, 6)]
    assert all(volume(t, vertices) for t in combinations(range(8), 4))
    previous = hull(list(range(5)), vertices)
    for i, visible in [(5, ["023", "034"]), (6, ["014", "134"]), (7, ["012"])]:
        faces = hull(list(range(i + 1)), vertices)
        assert previous - faces == set(map(frozenset, named(*visible)))
        previous = faces
    outside = frozenset(named("0235", "0345", "0146", "1346"))
    cycle = named(
        "0235", "0237", "1237", "1347", "1346", "0146", "0147", "0347", "0345"
    )
    assert {t for t in cycle if 7 not in t} == outside
    assert len(set(cycle[-1]) & set(cycle[0])) == 3
    geo["verify"](vertices, cycle)
    h = (0, 0, 0, 0, 0, 4, 4, -1)
    assert (
        min(gap(t, i, vertices, h) for t in cycle for i in range(8) if i not in t)
        == 640
    )
    smaller = tilings(7, vertices)
    fixed_meshes = {m for m in smaller if outside <= m}
    assert fixed_meshes == {outside | local_two, outside | local_three}
    assert all(enum["path_in_dual"](sorted(m)) for m in fixed_meshes)
    traversal = run_path(str(ROOT / "gluing/assemble.py"))["traversal"]
    cyclic = {
        m
        for m in smaller
        if next(traversal(list(map(frozenset, sorted(m))), True), None)
    }
    assert len(smaller) == 25 and len(cyclic) == 15 and not fixed_meshes & cyclic
    assert min(len(outside - m) for m in cyclic) == 2
    restored = named("0123", "0136", "0346", "0345", "0235")
    assert frozenset(restored) in cyclic and len(outside - set(restored)) == 2
    assert len(set(restored[0]) & set(restored[-1])) == 3
    geo["verify"](vertices[:7], restored)
    print(
        "Two-spoke cyclic input: both fixed-exterior completions have paths, neither a cycle; minimum cell loss for a cycle is two."
    )


def main():
    assert all(volume(t) for t in combinations(range(9), 4))
    current = hull(list(range(5)))
    assert current == set(
        map(frozenset, named("012", "023", "123", "014", "034", "134"))
    )
    for i, visible in [(5, ["023"]), (6, ["034"]), (7, ["014", "134"]), (8, ["012"])]:
        nxt = hull(list(range(i + 1)))
        assert current - nxt == set(map(frozenset, named(*visible)))
        assert len(nxt) == 2 * (i + 1) - 4 and set().union(*nxt) == set(range(i + 1))
        current = nxt
    rim = set().union(*(f for f in current if tip in f)) - {tip}
    assert rim == {0, 1, 2}
    star = [t for t in host if tip in t]
    assert set().union(*map(set, star)) - rim - {tip} == {3, 4}
    assert frozenset(t for t in host if tip not in t) == fixed
    assert min(gap(t, k) for t in host for k in range(9) if k not in t) == 640
    geo["verify"](points, host)
    geo["verify"](points[:8], repair)
    small = tilings(8)
    large = tilings(9)
    assert (len(small), len(large)) == (138, 934)
    good = {m for m in small if enum["path_in_dual"](sorted(m)) is not None}
    assert len(good) == 130
    preservers = {m for m in small if fixed <= m}
    assert (
        preservers == {fixed | local_two, fixed | local_three} and not preservers & good
    )
    assert frozenset(host) in large and frozenset(repair) in good
    assert fixed - set(repair) == {(0, 3, 4, 6)}
    counts = Counter()
    for mesh in large:
        star = [t for t in mesh if tip in t]
        private = set().union(*map(set, star)) - rim - {tip}
        if len(private) > 2:
            continue
        frozen = mesh - set(star)
        if enum["path_in_dual"](sorted(mesh)) is None:
            continue
        assert any(frozen <= m for m in small)
        counts[len(private), any(frozen <= m for m in good)] += 1
    assert counts == {(0, True): 124, (1, True): 130, (2, True): 179, (2, False): 4}
    print("934 full meshes, 138 after deletion, 130 Hamiltonian after deletion.")
    print("Two-spoke Hamiltonian inputs: 179 admit Hamiltonian descent and 4 do not.")
    print(
        "Selected regular input: 2 geometric completions, neither Hamiltonian; dropping 0346 suffices."
    )


if __name__ == "__main__":
    main()
    cycle_example()
