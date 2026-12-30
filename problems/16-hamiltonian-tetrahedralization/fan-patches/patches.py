"""Direct signed-boundary and polygon-flip audits of the two marked patches."""
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import lcm
from strips import diagonals, has_path


FIVE = dict(q=[(6, -1), (0, 3), (-3, 1), (-2, -2), (1, -1)],
            w=[1, 0, 2, 0, 0],
            far={"014": 13, "134": 13, "123": 26},
            other={"034"}, contacts=("04p", "01p"))
SEVEN = dict(q=[(0, 0), (10, 0), (20, -5), (10, 10), (15, 20), (0, 10), (-40, 12)],
             w=[16, 0, 0, 1, 4, 0, 60],
             far={"016": 80, "156": 80, "125": 50, "235": 50, "345": 150},
             other={"012", "234", "456"}, contacts=("06p", "12p"))


def triples(t):
    return ["".join(u) for u in combinations(t, 3)]


def orient(a, b, c, d):
    x, y, z = [s-t for s, t in zip(b, a)]
    u, v, w = [s-t for s, t in zip(c, a)]
    r, s, t = [s-t for s, t in zip(d, a)]
    return x*(v*t-w*s)-y*(u*t-w*r)+z*(u*s-v*r)


def direct(vertices, far):
    """All oriented cell lists, independently of any polygon-flip characterization.

    Any actual filling extends every partial list drawn from it by matching
    an unmet boundary face or cancelling an unmatched interior face.
    Only one cell per oriented face is permitted. The positive volume
    bound and the constraints below are necessary at every stage.
    """
    facets = {}
    facing = defaultdict(set)
    volume = {}
    for k in combinations(sorted(vertices), 4):
        t = "".join(k)
        det = orient(*(vertices[i] for i in k))
        assert det, k
        volume[t] = abs(det)
        facets[t] = {(t[:i]+t[i+1:], (-1)**i * (1 if det > 0 else -1))
                     for i in range(4)}
        for side in facets[t]:
            facing[side].add(t)
    initial = [t+"p" for t in far]
    boundary = Counter()
    for t in initial:
        for f, sign in facets[t]:
            boundary[f] += sign
    target = {(f, sign) for f, sign in boundary.items() if sign}
    assert len(target) == 2*len(far)+2
    assert all(abs(s) == 1 for f, s in target)
    forbidden = {(f, -sign) for f, sign in target}
    answer = set()

    def extend(chosen, required, used, left):
        if not required:
            assert not left
            answer.add(frozenset(chosen))
            return
        if left <= 0:
            return
        options = None
        for side in sorted(required):
            cells = [t for t in facing[side] if volume[t] <= left
                     and facets[t].isdisjoint(used | forbidden)]
            if not cells:
                return
            if options is None or len(cells) < len(options):
                options = cells
        for t in options:
            new = required - facets[t]
            for f, sign in facets[t] - required:
                new.add((f, -sign))
            extend(chosen + [t], new, used | facets[t], left-volume[t])

    extend([], target, set(), sum(volume[t] for t in initial))
    return answer


def check(q, w, far, other, contacts):
    n = len(q)
    labels = "".join(map(str, range(n)))
    den = lcm(*(1+x for x in w))
    vertices = {i: tuple(x * (den//(1+h)) for x in (*point, 1))
                for i, point, h in zip(labels, q, w)}
    vertices["p"] = (0, 0, 0)

    def area(t):
        a, b, c = [q[int(i)] for i in t]
        return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])

    def D(t, r):
        return orient(*[(*q[int(i)], w[int(i)]) for i in t+r])

    assert all(area(t) != 0 for t in triples(labels))
    if n == 7:
        assert {t for t in triples(labels) if area(t) < 0} == {
            "012", "126", "134", "234", "356", "456"}
    support = {}
    for t in triples(labels):
        values = [(1 if area(t) > 0 else -1)*D(t, r) for r in labels if r not in t]
        assert 0 not in values
        if min(values) > 0:
            support[t] = min(values)
    assert set(support) == set(far) | other
    assert all(support[t] == v for t, v in far.items())

    @cache
    def positives(i, j):
        if j == i+1:
            return (frozenset(),)
        return tuple(L | R | {f"{i}{k}{j}"} for k in range(i+1, j)
                     if area(f"{i}{k}{j}") > 0
                     for L in positives(i, k) for R in positives(k, j))

    all_tris = positives(0, n-1)
    assert len(all_tris) == len(set(all_tris))
    assert frozenset(far) in all_tris
    flip_meshes = set()
    edges = set()

    def visit(U, extra):
        A = frozenset(diagonals(U))
        flip_meshes.add(frozenset([t+"p" for t in U] + extra))
        for d, (x, y) in diagonals(U).items():
            quad = "".join(sorted(set(x+y)))
            other_diag = "".join(i for i in quad if i not in d)
            r, = set(y) - set(x)
            if D(x, r) < 0:
                continue
            V = (U - {x, y}) | {"".join(sorted(i+other_diag)) for i in d}
            if V in all_tris:
                edges.add((A, frozenset(diagonals(V))))
                visit(V, extra+[quad])

    visit(set(far), [])
    exact = direct(vertices, far)
    assert exact == flip_meshes
    assert len(exact) == len(all_tris) == (6 if n == 7 else 3)
    good = set()
    for mesh in exact:
        a, b = [next(t for t in mesh if set(f) <= set(t)) for f in contacts]
        if has_path(sorted(mesh), a, b):
            good.add(mesh)
    if n == 7:
        assert not good
        table = [frozenset(u.split()) for u in (
            "16 15 25 35", "16 15 13 35", "05 15 25 35",
            "05 15 13 35", "05 03 13 35", "05 03 13 04")]
        assert {frozenset(diagonals(U)) for U in all_tris} == set(table)
        assert {(table.index(a), table.index(b)) for a, b in edges} == {
            (0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (4, 5)}
        complete = "012 016 156 125 235 234 345 456".split()
        assert set(complete) == set(support)
        assert all(len(set(x+y)) == 4 for x, y in zip(complete, complete[1:]))
    else:
        assert area("034") == -5
        path = "024p 234p 1234 0124 012p".split()
        assert good == {frozenset(path)}
        assert all(len(set(x+y)) == 5 for x, y in zip(path, path[1:]))
    print(f"{n} sites: {len(exact)} direct fillings, {len(good)} successful,"
          f" {len(edges)} directed polygon flips")


if __name__ == "__main__":
    assert __debug__, "Run without -O"
    for data in (FIVE, SEVEN):
        check(**data)
