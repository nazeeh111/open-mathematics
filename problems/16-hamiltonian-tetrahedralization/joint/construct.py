"""Construct and verify the prescribed degree-two systems of the double-cap paper.

Python 3.10+, integers only. The constructive theorem here requires a convex
vertex set in general position. This program explicitly checks that hypothesis.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
import json
from pathlib import Path


def check(condition, message):
    if not condition:
        raise ValueError(message)


def key(labels):
    return tuple(sorted(labels))


def faces(t):
    return combinations(t, 3)


def incidence(mesh):
    adj = defaultdict(list)
    for i, t in enumerate(mesh):
        for f in faces(t):
            adj[f].append(i)
    return adj


def circuit_count(mesh, active):
    """Selected internal edges have maximum degree two."""
    inc = incidence(mesh)
    graph = [set() for _ in mesh]
    for f in active:
        if len(inc[f]) == 2:
            i, j = inc[f]
            graph[i].add(j)
            graph[j].add(i)
    seen = set()
    cycles = []
    for v in range(len(graph)):
        if v in seen:
            continue
        todo, comp = [v], []
        while todo:
            i = todo.pop()
            if i in seen:
                continue
            seen.add(i)
            comp.append(i)
            todo.extend(graph[i] - seen)
        if all(len(graph[i]) == 2 for i in comp):
            cycles.append(len(comp))
    return sorted(cycles)


class Geometry:
    def __init__(self, points):
        self.pts = tuple(tuple(p) for p in points)
        self.V = tuple(range(len(points)))
        check(len(points) >= 5, "need at least five points")
        check(all(len(p) == 3 and all(type(x) is int for x in p) for p in self.pts),
              "expected integer triples")
        for i, j, k in combinations(self.V, 3):
            a, b, c, d = self.plane((i, j, k))
            for x, y, z in self.pts[k+1:]:
                check(a*x+b*y+c*z+d != 0, "four coplanar inputs")
        self.boundary = self.hull(self.V)
        check(len(self.boundary) == 2*len(points)-4, "some input is not extreme")

    @lru_cache(maxsize=150000)
    def plane(self, f):
        p, q, r = (self.pts[i] for i in f)
        x, y, z = (b-a for a, b in zip(p, q))
        u, v, w = (b-a for a, b in zip(p, r))
        normal = y*w-z*v, z*u-x*w, x*v-y*u
        return (*normal, -sum(a*b for a, b in zip(normal, p)))

    def det(self, f, v):
        a, b, c, d = self.plane(f)
        x, y, z = self.pts[v]
        return a*x + b*y + c*z + d

    def hull(self, vertices):
        """Beneath and beyond, storing the inward sign on each triangle."""
        wall = {}

        def add(t):
            for i, v in enumerate(t):
                f = t[:i]+t[i+1:]
                if f in wall:
                    del wall[f]
                else:
                    wall[f] = 1 if self.det(f, v) > 0 else -1

        add(vertices[:4])
        for v in vertices[4:]:
            visible = [f for f, s in wall.items() if s*self.det(f, v) < 0]
            check(visible, "nonextreme input")
            for f in visible:
                add(f+(v,))
        return frozenset(wall)

    def delete(self, vertices, wall, x):
        """Only triples of neighbors can become new faces."""
        hood = set().union(*(set(f) for f in wall if x in f)) - {x}
        out = set(f for f in wall if x not in f)
        for f in combinations(sorted(hood), 3):
            s = 1 if self.det(f, x) > 0 else -1
            if all(u == x or s*self.det(f, u) <= 0 for u in vertices):
                out.add(f)
        check(len(out) == len(wall)-2, "invalid new boundary")
        return frozenset(out)


def track(edges, z, t):
    """Read a simple edge chain in its order from z to t."""
    steps = set(edges)
    vertices = [z]
    while vertices[-1] != t:
        i = vertices[-1]
        e, = (e for e in steps if i in e)
        j, = set(e)-{i}
        steps.remove(e)
        vertices.append(j)
    check(not steps and len(vertices) == len(set(vertices)), "bad chain")
    return vertices


def pairs(chain):
    return [key(p) for p in zip(chain, chain[1:])]


def two_shell(geom, wall, dx, dy, inner, x, y):
    """At most three specified meshes. dx, dy are the single deletions."""
    z, t = sorted(next(iter(set(f)-{x, y})) for f in wall if x in f and y in f)
    A, B = dx - wall, dy - wall
    L = track((key(set(f)-{y}) for f in A if y in f), z, t)
    R = track((key(set(f)-{x}) for f in B if x in f), z, t)
    check(set(L) & set(R) == {z, t}, "additional common neighbor")
    wings = (A | B) & inner
    cells = [key((*f, x if f in A else y)) for f in sorted(wings)]
    K = set(inner - wall - wings)
    check(len(K) >= 2 and len(K) == len(L)+len(R)-4, "bad common polygon")

    def earlier(a, b):
        return geom.det((x, y, a), b)*geom.det((x, y, z), t) > 0

    # Peel the triangulated common polygon. These are choices of a seam,
    # not further deletions from the convex hull.
    while len(K) > 2:
        counts = Counter(i for f in K for i in f)
        ear = min(i for i, m in counts.items() if m == 1)
        f, = (f for f in K if ear in f)
        K.remove(f)
        if ear not in (L[0], L[-1]):
            side, u = (L, x) if ear in L else (R, y)
            side.remove(ear)
            cells.append(key((*f, u)))
        else:
            start = ear == L[0]
            k = 1 if start else -2
            go_left = earlier(L[k], R[k]) == start
            new = L[k] if go_left else R[k]
            cells.append(key((x, y, ear, new)))
            cells.append(key((*f, y if go_left else x)))
            i = 0 if start else -1
            (L if go_left else R).pop(i)
            (R if go_left else L)[i] = new

    # For the last quadrilateral retain exactly the monotone seams.
    nout = 0
    for choice in range(4):
        rem = set(pairs(L))
        mesh = cells.copy()
        for i, f in enumerate(sorted(K)):
            if choice & (1 << i):
                rem.symmetric_difference_update(combinations(f, 2))
                mesh.append(key((*f, x)))
            else:
                mesh.append(key((*f, y)))
        if Counter(i for e in rem for i in e).most_common(1)[0][1] > 2:
            continue
        walk = track(rem, L[0], L[-1])
        if all(earlier(i, j) for i, j in zip(walk, walk[1:])):
            mesh.extend(key((x, y, *edge)) for edge in pairs(walk))
            nout += 1
            yield tuple(sorted(mesh))
    check(nout == 3, "expected three seams")


def routes(mesh, base, prescribed, forest=True):
    """Exact degree search. Each base triangle is a free terminal."""
    inc = incidence(mesh)
    boundary = {f for f, row in inc.items() if len(row) == 1}
    check(base <= boundary, "a base is missing")
    check(prescribed <= boundary - base, "unexpected prescribed face")
    available = base | (set(inc)-boundary)
    fixed = set(prescribed)
    rows = [set(faces(t)) for t in mesh]

    def fill(due, free, used):
        if not due:
            if not forest or not circuit_count(mesh, used):
                yield frozenset(used)
            return
        best, size = None, 100
        for i in sorted(due):
            options = rows[i] & free
            want = 2 - len(rows[i] & used)
            if want < 0 or want > len(options):
                return
            count = 1 if want in (0, len(options)) else 6 if (
                len(options) == 4 and want == 2) else len(options)
            if count < size:
                best, size = (i, options, want), count
        i, options, want = best
        order = sorted(options, key=lambda f: (f in base, f))
        for selected in combinations(order, want):
            yield from fill(due-{i}, free-options, used.union(selected))

    yield from fill(set(range(len(mesh))), available, fixed)


def bipyramids(geom, V, wall):
    a, b = (i for i in V if sum(i in f for f in wall) == 3)
    rim = sorted(set(V)-{a, b})
    return (tuple(key((a, b, *edge)) for edge in combinations(rim, 2)),
            tuple(key((*rim, u)) for u in (a, b)))


def construct(geom, marks):
    """Adaptive shell descent. Favor fewer circuits in the removed part."""
    check(marks <= geom.boundary and not len(marks) % 2, "invalid marks")
    V, wall, pending = geom.V, geom.boundary, set(marks)
    selected = set(marks)
    mesh = []
    trace = []

    def choice(new, variants, label):
        base = new - wall
        specified = pending - new
        for cells in variants:
            for active in routes(cells, base, specified):
                yield (label, new, cells, active)

    while len(V) > 5:
        stars = {i: {f for f in wall if i in f} for i in V}
        hood = {i: set().union(*stars[i]) - {i} for i in V}
        saved = {}

        def delete(x):
            if x not in saved:
                saved[x] = geom.delete(V, wall, x)
            return saved[x]

        def steps():
            # Preference only. All single deletions remain available.
            for x in sorted(V, key=lambda i: (-len(stars[i] & pending),
                                               len(stars[i]), i)):
                dx = delete(x)
                cap = tuple(key((*f, x)) for f in sorted(dx-wall))
                yield from choice(dx, [cap], (x,))
            if len(V) < 7:
                return
            for x, y in sorted({e for f in wall for e in combinations(f, 2)}):
                if len(hood[x] & hood[y]) != 2:
                    continue
                dx, dy = delete(x), delete(y)
                common = (sum(y in f for f in dx-wall) +
                          sum(x in f for f in dy-wall) - 2)
                if common < 2:
                    continue
                new = geom.delete(tuple(i for i in V if i != x), dx, y)
                variants = two_shell(geom, wall, dx, dy, new, x, y)
                yield from choice(new, variants, (x, y))

        best = None
        lower = len(circuit_count(mesh, selected))
        for label, new, cells, active in steps():
            score = len(circuit_count(mesh+list(cells), selected | active))
            if best is None or score < best[0]:
                best = score, label, new, cells, active
            if score == lower:
                break
        check(best is not None, "no reduction")
        _, label, new, cells, active = best
        trace.append(label)
        base = new - wall
        pending = (pending & new) | (active & base)
        check(not len(pending) % 2, "parity violated")
        selected.update(active)
        mesh.extend(cells)
        V, wall = tuple(i for i in V if i not in label), new

    best = None
    for cells in bipyramids(geom, V, wall):
        for active in routes(cells, set(), pending, forest=False):
            result = mesh+list(cells), selected | active
            score = len(circuit_count(*result))
            if best is None or score < best[0]:
                best = score, result
    check(best is not None, "no terminal filling")
    return best[1][0], best[1][1], trace


def audit(geom, marks, mesh, selected):
    """Fresh geometric test against the full original point set."""
    check(len(mesh) == len(set(mesh)), "repeated cell")
    inc = incidence(mesh)
    check(set(selected) <= inc.keys(), "spurious marked triangle")
    check({f for f, row in inc.items() if len(row) == 1} == geom.boundary,
          "incorrect boundary")
    check(selected & geom.boundary == marks, "exterior mismatch")
    for f, owners in inc.items():
        check(1 <= len(owners) <= 2, "wrong number of owners")
        d = [geom.det(f, next(iter(set(mesh[i])-set(f)))) for i in owners]
        if len(owners) == 2:
            check(d[0]*d[1] < 0, "same side at shared triangle")
        else:
            check(all(geom.det(f, i)*d[0] >= 0 for i in geom.V), "not supporting")
    check(all(sum(f in selected for f in faces(t)) == 2 for t in mesh),
          "degree condition failed")
    # Opposite orientations on every internal triangle and the original
    # outward boundary give multiplicity one. Check volume separately.
    target = sum(abs(geom.det(f, geom.V[0])) for f in geom.boundary)
    total = sum(abs(geom.det(t[:3], t[3])) for t in mesh)
    check(target == total, "volume mismatch")
    return dict(vertices=len(geom.V), cells=len(mesh), marks=len(marks),
                paths=len(marks)//2, cycle_lengths=circuit_count(mesh, selected),
                volume_times_six=total)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("data", type=Path)
    parser.add_argument("--out", type=Path)
    opt = parser.parse_args()
    raw = json.loads(opt.data.read_text())
    geom = Geometry(raw["vertices"])
    marks = {key(f) for f in raw.get("marks", [])}
    mesh, selected, trace = construct(geom, marks)
    report = audit(geom, marks, mesh, selected)
    if opt.out:
        opt.out.write_text(json.dumps(dict(cells=mesh, selected=sorted(selected),
                                           deletions=trace), indent=2)+"\n")
    print(json.dumps(dict(report, double_steps=sum(len(v) == 2 for v in trace))))


if __name__ == "__main__":
    main()
