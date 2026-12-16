"""Independent replay in affine rational coordinates.

Use the project's circuit-based convex hull enumerator on ten labels,
with the three complement cells retained. Reconstruct visit matchings
by selecting dual edges of prescribed degrees. The signed-face generator
and the prescribed-pair traversal routine are not imported.
"""
from collections import Counter
from fractions import Fraction
from functools import reduce
from itertools import combinations
from operator import xor
from runpy import run_path

from data import (BASE, CAPS, CHART, EXTERIOR, INITIAL, LOCAL, OTHER_APEX,
                  OUTSIDE_FLIP, POINTS, PORTS, ROOT)

enumerator = run_path(str(ROOT.parent / "obstruction" / "enumerate.py"))
orient = enumerator["orient"]
complex_data = enumerator["complex_data"]


def name(t):
    return "".join(sorted(t))


def hull(vertices):
    forced = set()
    for f in combinations(vertices, 3):
        tests = [orient(*(vertices[k] for k in (*f, v))) for v in vertices if v not in f]
        if min(tests) >= 0 or max(tests) <= 0:
            assert all(tests)
            forced.add(frozenset(f))
    assert len(forced) == 2*len(vertices)-4
    return forced


def mesh_list(local, caps):
    tet, comp, inner, owners = complex_data([local[v] for v in LOCAL])
    strings = [name(LOCAL[j] for j in row) for row in tet]
    fixed = [strings.index(name(f+"p")) for f in caps.split()]
    assert len(fixed) == 3 and all(j in comp[i] for i, j in combinations(fixed, 2))
    pending = reduce(xor, (inner[i] for i in fixed))
    common = set.intersection(*(comp[i] for i in fixed))

    def visit(choices, possible, boundary):
        if not boundary:
            yield tuple(sorted(strings[i] for i in choices))
            return
        eligible = min((possible & owners[f] for f in sorted(boundary)), key=len)
        for j in eligible:
            yield from visit(choices+[j], possible & comp[j], boundary ^ inner[j])

    return list(visit([], common, pending))


def graph(cells):
    g = [set() for _ in cells]
    for i, j in combinations(range(len(cells)), 2):
        if len(set(cells[i]) & set(cells[j])) == 3:
            g[i].add(j)
            g[j].add(i)
    return g


def pairings(cells, mask='012345'):
    g = graph(cells)
    n = len(g)
    ends = [[] for _ in g]
    for i, p in enumerate(PORTS):
        (v,) = (j for j, t in enumerate(cells) if set(p) <= set(t))
        if str(i) in mask:
            ends[v].append(str(i))
    answer = set()
    left = [2-len(k) for k in ends]
    assert min(left) >= 0
    comp = list(range(n))

    def assign(U):
        if not U:
            pairs = {}
            for j in range(n):
                pairs.setdefault(comp[j], []).extend(ends[j])
            assert sorted(map(len, pairs.values())) == [2]*(len(mask)//2)
            answer.add("/".join(sorted(name(pair) for pair in pairs.values())))
            return
        # At one node choose all its remaining incident edges at once.
        i = min(U, key=lambda v: len(g[v] & U)-left[v])
        avail = [j for j in g[i] & U if left[j]]
        for nbrs in combinations(avail, left[i]):
            join = [comp[j] for j in (i, *nbrs)]
            if len(join) != len(set(join)):
                continue  # a closed component
            old = comp[:]
            for j in nbrs:
                left[j] -= 1
            comp[:] = [join[0] if v in join else v for v in comp]
            assign(U-{i})
            comp[:] = old
            for j in nbrs:
                left[j] += 1

    assign(set(range(n)))
    return answer


def whole_path(cells):
    # Use the actual cell graph, with no prescribed matching or terminals.
    g = graph(cells)
    n = len(g)
    leaves = [v for v in range(n) if len(g[v]) == 1]
    if len(leaves) > 2:
        return False

    def visit(i, U):
        if not U:
            return True
        live = U | {i}
        if sum(len(g[j] & live) < 2 for j in U) > 1:
            return False
        return any(visit(j, U-{j}) for j in g[i] & U)

    return any(visit(k, set(range(n))-{k}) for k in (leaves[:1] or range(n)))


def check(case):
    pts = {}
    for k, q in POINTS[case].items():
        h = sum(a*b for a, b in zip(q, CHART[case]))
        assert h > 0
        pts[k] = tuple(Fraction(x, h) for x in q[:3])
    local = {k: pts[k] for k in LOCAL}
    extreme = hull(local)
    assert {name(f) for f in extreme if "p" not in f} == set(map(name, BASE + CAPS[case].split()))
    sizes = {}

    def volume(t):
        k = name(t)
        if k not in sizes:
            sizes[k] = abs(orient(*(pts[u] for u in k)))
            assert sizes[k] > 0
        return sizes[k]

    def total(L):
        return sum(map(volume, L))

    lists = mesh_list(local, CAPS[case])
    lines = (ROOT / (case + ".txt")).read_text().splitlines()
    expected = {}
    for line in lines:
        cells, codes = line.split(" |")
        key = tuple(cells.split())
        assert key not in expected
        expected[key] = set(codes.split())
    assert sorted(lists) == sorted(expected)
    v = total(INITIAL)
    ok = Counter()
    minima = [float('inf')]*3
    sharp = Counter()
    for m in lists:
        assert total(m) == v
        words = pairings(m)
        assert words == expected[m]
        for i, request in enumerate(("05", "01/25", "01/23/45")):
            if i == 2:
                if request in words:
                    sharp[len(m)] += 1
                    minima[i] = min(minima[i], len(m))
                if case == "sharp" and len(m) < 14:
                    assert all({"05", "12", "34"}.intersection(w.split("/")) for w in words)
            elif len(m) < minima[i] and request in pairings(m, request.replace("/", "")):
                minima[i] = len(m)
        if case in EXTERIOR:
            yes = whole_path(m + tuple(EXTERIOR[case].split()))
            assert yes == any(not {"05", "12", "34"}.intersection(w.split("/")) for w in words)
            if yes:
                ok[len(m)] += 1

    if case == "sharp":
        assert minima == [12, 12, 14] and sharp[14] == 6
    if case == "two":
        assert minima[1] == 13
    print(case, "visit minima", minima)
    if case in EXTERIOR:
        full = hull(pts)
        assert {name(f) for f in full if "p" not in f} == set(map(name, BASE)) | {
            t.replace("p", "") for t in EXTERIOR[case].split()}
        vol = total(INITIAL + EXTERIOR[case].split())
        paths = [s.split() for s in (OUTSIDE_FLIP[case], OTHER_APEX[case])]
        for d in (4, 5):
            for S in combinations(pts, d):
                v = enumerator["minimal_dependence"]([pts[k] for k in S])
                if not v:
                    continue
                L = {k for k, a in zip(S, v) if a > 0}
                R = set(S)-L
                assert min(len(L), len(R)) >= 2
                for path in paths:
                    assert not (any(L <= set(t) for t in path) and
                                any(R <= set(t) for t in path))
        for cells in paths:
            assert len(set(cells)) == len(cells)
            assert total(cells) == vol
            assert all(i+1 in nbrs for i, nbrs in enumerate(graph(cells)[:-1]))
    print(case, len(lists), "circuit completions. Frozen whole paths by local size",
          dict(sorted(ok.items())) if case in EXTERIOR else "not applicable")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for verification")
    for example in POINTS:
        check(example)
