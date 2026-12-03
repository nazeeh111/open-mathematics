"""Verify four explicit oriented fillings for the exceptional nine-vertex chamber."""

from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
from runpy import run_path

mesh = run_path(str(Path(__file__).with_name("six-assembly.py")))["mesh"]
original = mesh("S", 3, 3)[0]
quadrilaterals = [{0, 3, 5, 7}, {0, 4, 6, 8}]


def parse(cells):
    return tuple(tuple(map(int, code)) for code in cells.split())


# Each word lists the tetrahedra in cyclic order, starting at cap 123.
witnesses = {
    "positive": parse("1235 0125 0156 0146 0124 0248 0278 0237 0235"),
    "nonpositive": parse("1237 0127 0278 0248 0246 1246 0126 0156 0135 0137"),
    "extra-1246": parse("1235 1256 0256 0246 0248 0278 0237 0235"),
    "extra-1248": parse("1237 1278 0178 0148 0146 0156 0135 0137"),
}


def boundary_of(simplex):
    return [(simplex[:j] + simplex[j + 1 :], (-1) ** j) for j in range(len(simplex))]


def input_boundary():
    owners = defaultdict(list)
    for i, cell in enumerate(original):
        for f, inc in boundary_of(cell):
            owners[f].append((i, inc))
    signs = {0: 1}
    pending = [0]
    for i in pending:
        for f, inc in boundary_of(original[i]):
            for j, other in owners[f]:
                if j == i:
                    continue
                required = -signs[i] * inc * other
                if j not in signs:
                    signs[j] = required
                    pending.append(j)
                assert signs[j] == required
    assert len(signs) == len(original)
    return {
        f: signs[i] * inc
        for f, rows in owners.items()
        if len(rows) == 1
        for i, inc in rows
    }


def polygon_order(q, boundary):
    edges = Counter()
    for f, s in boundary.items():
        if set(f) <= q:
            for e, h in boundary_of(f):
                edges[e] += s * h
    nxt = {a: b for e, s in edges.items() if s for a, b in [e if s > 0 else e[::-1]]}
    ring = [min(q)]
    while nxt[ring[-1]] != ring[0]:
        assert nxt[ring[-1]] not in ring
        ring.append(nxt[ring[-1]])
    assert set(ring) == q
    return ring


def permutation_sign(values):
    return (-1) ** sum(a > b for i, a in enumerate(values) for b in values[i + 1 :])


def verify(case, cycle):
    extra = set(map(int, case[6:])) if case.startswith("extra-") else None
    large = quadrilaterals + ([extra] if extra else [])
    old = input_boundary()
    supports = {}
    for q in large:
        for t in combinations(polygon_order(q, old), 3):
            supports[tuple(sorted(t))] = permutation_sign(t), q
    for t, s in old.items():
        if not any(set(t) <= q for q in large):
            supports[t] = (s, set(t))
    target = old.copy()
    if extra:
        for t in combinations(sorted(extra), 3):
            if t in old:
                del target[t]
            else:
                target[t] = supports[t][0]
    additional = {}
    if case == "positive":
        additional[(0, 1, 2, 5)] = 1
    if case == "nonpositive":
        additional = {(0, 1, 2, 6): -1, (0, 1, 2, 7): 1}
    assert len(set(cycle)) == len(cycle) and all(tuple(sorted(t)) == t for t in cycle)
    faces = Counter()
    owners = Counter()
    for t in cycle:
        assert not any(set(t) <= q for q in large)
        signs = {
            h * supports[f][0]
            for f, h in boundary_of(t)
            if f in supports and not set(t) <= supports[f][1]
        }
        if t in additional:
            signs.add(additional[t])
        assert len(signs) == 1, (case, t, signs)
        (orientation,) = signs
        for f, h in boundary_of(t):
            faces[f] += orientation * h
            owners[f] += 1
    assert {f: s for f, s in faces.items() if s} == target
    assert all(count == (1 if f in target else 2) for f, count in owners.items())
    assert all(
        len(set(t) & set(cycle[(j + 1) % len(cycle)])) == 3 for j, t in enumerate(cycle)
    )
    cap = (1, 2, 3)
    assert set(cap) <= set(cycle[0])
    assert any({1, 2} <= set(t) for t in (cycle[-1], cycle[1]))
    return len(cycle)


if __name__ == "__main__":
    for case, cycle in witnesses.items():
        print(case, verify(case, cycle))
