"""Construct the cycle cover of cycle-covers.tex on rational vertices.

Run with assertions enabled. Subsets of labels are frozensets. Polygons are
cyclic lists stored as tuples, oriented by the projection from the chosen pole.
Only standard Python is used. Enumeration of colorings can be exponential.
"""

import argparse
import json
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, pairwise
from math import lcm
from pathlib import Path


def bag(*a):
    return frozenset(a)


def only(a):
    (z,) = a
    return z


def edges(P):
    return [bag(i, j) for i, j in zip(P, P[1:] + P[:1])]


def boundary(T):
    return [T - {v} for v in sorted(T)]


def index(L, fn=edges):
    inc = defaultdict(list)
    for t in L:
        for f in fn(t):
            inc[f].append(t)
    return inc


def segments(polys, cuts):
    inc = index(polys)
    fresh = set(polys)
    while fresh:
        stack = [min(fresh)]
        fresh.remove(stack[0])
        for u in stack:
            for e in edges(u):
                if e not in cuts:
                    for v in inc[e]:
                        if v in fresh:
                            stack.append(v)
                            fresh.remove(v)
        yield sorted(stack)


def border(F):
    nxt = {}
    inc = index(F)
    for f in F:
        for a, b in zip(f, f[1:] + f[:1]):
            if len(inc[bag(a, b)]) == 1:
                assert a not in nxt
                nxt[a] = b
    i = first = min(nxt)
    loop = []
    while nxt:
        loop.append(i)
        i = nxt.pop(i)
    assert i == first
    return tuple(loop)


def around(v, f):
    i = f.index(v)
    return f[i - 1], f[(i + 1) % len(f)]


def rotate(L, v):
    i = L.index(v)
    return L[i:] + L[:i]


def fan(L, v=None):
    q = rotate(L, v) if v is not None else L
    return [bag(q[0], q[i], q[i + 1]) for i in range(1, len(q) - 1)]


def read_points(L):
    if not all(len(v) == 3 and all(type(x) in (int, str) for x in v) for v in L):
        raise ValueError("use integer or quoted rational triples")
    W = [tuple(map(Fraction, v)) for v in L]
    k = lcm(*(x.denominator for v in W for x in v))
    return [tuple(int(k * x) for x in v) for v in W]


def diff(x, y):
    return tuple(a - b for a, b in zip(x, y))


def cross(u, v):
    a, b, c = u
    d, e, f = v
    return b * f - c * e, c * d - a * f, a * e - b * d


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


class Geometry:
    def __init__(self, points):
        self.P = points
        self.log = []

    def det(self, a, b, c, d):
        p = self.P
        return dot(cross(diff(p[b], p[a]), diff(p[c], p[a])), diff(p[d], p[a]))

    def facets(self, V):
        p = self.P
        F = set()
        for i, j, k in combinations(sorted(V), 3):
            n = cross(diff(p[j], p[i]), diff(p[k], p[i]))
            if n == (0, 0, 0):
                raise ValueError("collinear triple")
            z = dot(n, p[i])
            pos = neg = False
            facet = []
            for a in V:
                d = dot(n, p[a]) - z
                if d > 0:
                    pos = True
                elif d < 0:
                    neg = True
                else:
                    facet.append(a)
                if pos and neg:
                    break
            if pos != neg:
                F.add(frozenset(facet))
        if not F or any(len([f for f in F if a in f]) < 3 for a in V):
            raise ValueError("expected the vertices of a full-dimensional polytope")
        nb = defaultdict(set)
        for a, b in combinations(F, 2):
            common = a & b
            if len(common) == 2:
                i, j = common
                nb[i].add(j)
                nb[j].add(i)
        rows = []
        for f in sorted(F, key=sorted):
            L = [min(f)]
            while len(L) < len(f):
                L.append(min((nb[L[-1]] & f) - set(L)))
            assert L[0] in nb[L[-1]]
            rows.append(tuple(L))
        return rows, nb

    def base(self, facets, p):
        def oriented(f):
            return f if self.det(p, *f[:3]) > 0 else f[:1] + f[:0:-1]

        return sorted(oriented(f) for f in facets if p not in f)

    def replacement(self, u, v):
        """All nonflat cells about the segment of opposite tips."""
        f = u & v
        assert len(f) == 3
        E = u ^ v
        r = [a | E for a in boundary(f) if self.det(*sorted(a | E))]
        assert len(r) in (2, 3)
        vol = lambda a: abs(self.det(*sorted(a)))
        assert sum(map(vol, r)) == vol(u) + vol(v)
        return r

    def attach(self, mesh, active, unvisited):
        waiting = set(unvisited)
        while waiting:
            owners = index(sorted(mesh, key=sorted), boundary)
            for v in sorted(waiting, key=sorted):
                f = next((e for e in boundary(v) if e in owners), None)
                if f is not None:
                    break
            assert f is not None and f not in active
            u = only(owners[f])
            cells = self.replacement(u, v)
            self.log.append("attach" + str(len(cells)))
            contacts = [e for e in boundary(u) if e in active]
            ends = [only(c for c in cells if e <= c) for e in contacts]
            assert len(ends) <= 2 and len(set(ends)) == len(ends)
            mid = [c for c in cells if c not in ends]
            path = ends[:1] + mid + ends[1:]
            active.update(a & b for a, b in pairwise(path))
            mesh.remove(u)
            mesh.update(cells)
            waiting.remove(v)

    def seed(self, cells, pair=None):
        if pair is None:
            return {cells[0]}, set()
        a, b = pair
        ring = self.replacement(a, b)
        assert len(ring) == 3
        self.log.append("seed")
        return set(ring), {u & v for u, v in combinations(ring, 2)}

    def tree(self, patch, p, marks):
        """Fill a convex tree region with the specified even set of ports."""
        assert not len(marks) % 2
        tips = {}
        if not marks:
            for e, L in index(patch).items():
                if len(L) != 2:
                    continue
                A, B = L
                chosen = next(
                    (
                        (a, b)
                        for a in A
                        if a not in e
                        for b in B
                        if b not in e
                        if len(self.replacement(e | {a, p}, e | {b, p})) == 3
                    ),
                    None,
                )
                if chosen:
                    tips[A], tips[B] = chosen
                    pair = [e | {a, p} for a in chosen]
                    break
            assert tips, ("unmarked region", patch)
        cells = [t | {p} for A in patch for t in fan(A, tips.get(A))]
        if not marks:
            assert all(c in cells for c in pair)
            mesh, active = self.seed(cells, pair)
            self.attach(mesh, active, set(cells) - set(pair))
            return mesh, active
        own = index(cells, boundary)
        parent = {cells[0]: None}
        q = [cells[0]]
        for u in q:
            for e in boundary(u):
                for v in own[e]:
                    if v not in parent:
                        q.append(v)
                        parent[v] = u
        assert len(q) == len(cells) and all(len(own[e]) == 1 for e in marks)
        active = set(marks)
        for u in reversed(q):
            if len(active.intersection(boundary(u))) % 2:
                active.add(u & parent[u])
        mesh = {u for u in cells if active.intersection(boundary(u))}
        self.attach(mesh, active, set(cells) - mesh)
        return mesh, active


def color(required, fixed):
    """Solve not-all-equal constraints. Assign unconstrained sites later."""

    def go(D):
        while True:
            choice = None
            change = False
            for f in required:
                seen = {D[x] for x in f if x in D}
                if len(seen) == 2:
                    continue
                L = [x for x in f if x not in D]
                if not L:
                    return
                if len(L) == 1:
                    D[L[0]] = 1 - only(seen)
                    change = True
                elif choice is None or len(L) < len(choice):
                    choice = L
            if not change:
                break
        if choice is None:
            return D
        for b in (0, 1):
            M = go({**D, choice[0]: b})
            if M is not None:
                return M

    return go(dict(fixed))


class Disk:
    """One chordless piece. Lists of tile labels retain the true subdivision."""

    def __init__(self, geom, p, faces, fixed, *, seed=0):
        self.g = geom
        self.p = p
        self.fixed = fixed
        self.far = faces
        self.inner = sorted({x for F in faces for x in F} - fixed.keys())
        self.S = {f: [f] for f in faces}
        self.order = None
        if seed:
            import random

            self.order = random.Random(seed)
        self.used = set()
        self.opt = {}
        self.reserved = {}

    def orient(self, a, b, c):
        return self.g.det(self.p, a, b, c)

    def can(self, F):
        for a, b, c in zip(F[-1:] + F[:-1], F, F[1:] + F[:1]):
            turn = self.orient(a, b, c)
            if turn < 0 or (turn == 0 and b in self.inner):
                return False
        return True

    def mix(self):
        while True:
            pairs = list(index(self.S).values())
            if self.order:
                self.order.shuffle(pairs)
            for L in pairs:
                if len(L) != 2:
                    continue
                a, b = L
                r = border(L)
                if self.can(r):
                    self.S[r] = self.S.pop(a) + self.S.pop(b)
                    break
            else:
                break
        self.own = index(self.S)
        self.sing = {a for a in self.S if len(self.S[a]) == 1}
        self.nb = defaultdict(set)
        self.diags = {
            a: {e for e, L in index(T).items() if len(L) == 2} for a, T in self.S.items()
        }
        self.lock = {}
        for e, L in self.own.items():
            if len(L) != 2:
                continue
            for x, y in (tuple(e), tuple(e)[::-1]):
                self.nb[x].add(y)
                a, b = L
                if around(x, a)[1] == y:
                    a, b = b, a
                assert around(x, a)[0] == y == around(x, b)[1]
                v = self.orient(around(x, b)[0], x, around(x, a)[1])
                self.lock[x, y] = v if x in self.inner else 1
            assert min(self.lock[tuple(e)], self.lock[tuple(e)[::-1]]) <= 0

    def choose(self, T):
        """Trial permissions. Rotation is specified by x and its four neighbors."""

        def split(x, B):
            return any(x in e for e in self.diags[B])

        def clear(x):
            return (
                x in self.inner
                and len(self.nb[x]) == 4
                and x not in self.used
                and self.nb[x].isdisjoint(self.used)
            )

        def adj(F, x, y):
            return only(G for G in self.own[bag(x, y)] if F != G)

        candidates = []
        for A in sorted(T):
            for x in A:
                if not clear(x):
                    continue
                i, j = around(x, A)
                for a, b in ((i, j), (j, i)):
                    if self.lock[x, b] != 0:
                        continue
                    B = adj(A, x, b)
                    c = only(set(around(x, B)) - {b})
                    C = adj(B, x, c)
                    if C not in T:
                        continue
                    d = only(set(around(x, C)) - {c})
                    D = adj(C, x, d)
                    free = self.lock[b, x] > 0
                    if split(x, B):
                        if free:
                            prev = self.reserved.get((b, B))
                            if b in self.inner and len(self.nb[b]) >= 6 and prev is not None:
                                # Three consecutive sectors at b. Use the two
                                # rays left after merging both neighbors into B.
                                u, v = around(b, B)
                                left, right = (adj(B, b, t) for t in (u, v))
                                assert {left, right} == {A, prev}
                                start = only(set(around(b, left)) - {u})
                                end = only(set(around(b, right)) - {v})
                                if self.orient(start, b, end) <= 0:
                                    continue
                            kind = 1
                        elif clear(b) and split(b, B) and self.lock[b, x] == 0:
                            opp = only(set(around(b, B)) - {x})
                            if adj(B, b, opp) not in T:
                                continue
                            kind = 2
                        else:
                            continue
                    elif not split(x, D):
                        full = B in self.sing and D in self.sing
                        if not free and (full or len(A) != 3):
                            continue
                        if self.lock[d, x] <= 0 and (full or len(C) != 3):
                            continue
                        kind = 3
                    else:
                        continue
                    candidates.append((kind, x, (a, b, c, d), (A, B, C, D)))
        assert candidates, ("no permission", self.S, T)
        if self.order:
            self.order.shuffle(candidates)
        perm = candidates[0]
        kind, x, (a, b, c, d), ring = perm
        A, B, C, D = ring
        self.used.add(x)
        if kind == 1:
            self.reserved[b, B] = A
        if kind == 2:
            self.used.add(b)
        for F in ring if kind == 3 and set(ring) <= self.sing else [A]:
            self.opt.setdefault(F, perm)
        self.g.log.append("reserve" + str(kind))

    def marking(self):
        while True:
            H = self.sing - self.opt.keys()
            C = color(sorted(H), self.fixed)
            if C is not None:
                break
            T = set(H)
            for f in sorted(H):
                if color(sorted(T - {f}), self.fixed) is None:
                    T.remove(f)
            self.choose(T)
        for i in self.inner:
            C.setdefault(i, 0)

        def bad():
            return {F for F in self.sing if len({C[i] for i in F}) == 1}

        while True:
            B = bad()
            assert B <= self.opt.keys()
            for i in self.inner:
                C[i] ^= 1
                if bad() < B:
                    break
                C[i] ^= 1
            else:
                return C, B

    def fill(self):
        self.mix()
        C, bad = self.marking()
        mesh = set()
        active = set()

        def add(W, M):
            assert mesh.isdisjoint(W)
            mesh.update(W)
            active.update(M)

        p = self.p
        remove = set()
        clip = defaultdict(set)
        absorb = defaultdict(list)
        for F in sorted(bad):
            kind, x, r, ring = self.opt[F]
            self.g.log.append("repair" + str(kind))
            if kind in (1, 2):
                assert F == ring[0]
                e = bag(x, r[1])
                centers = e if kind == 2 else bag(x)
                absorb[ring[1]].append((e, F, centers))
                remove.add(F)
                continue
            # The center is opposite two monochromatic chains. Choose
            # which opposite flat spokes separate the two halves.
            j = ring.index(F)
            if j % 2:
                j -= 1
            A, B, J, D = ring[j:] + ring[:j]
            a, b, c, d = r[j:] + r[:j]
            if F == B or F == D:
                A, B, J, D = B, A, D, J
                a, c = c, a
            assert F in (A, J) and self.lock[x, b] == self.lock[x, d] == 0
            assert not {A, J} & remove
            remove.update((A, J))
            clip[B].add(x)
            clip[D].add(x)

            def half(f, u, v, pole, x=x):
                q = rotate(f, x)[1:]
                if q[0] != u:
                    q = q[::-1]
                assert q[0] == u and q[-1] == v
                assert len({C[i] for i in q}) == 1 and C[v] != C[pole]
                top = [bag(p, pole, s, t) for s, t in pairwise(q)]
                bot = [t | {pole} for t in fan(q + (x,), u)]
                return top[::-1] + bot

            path = half(A, a, b, c) + half(J, c, d, a)[::-1]
            add(path, {bag(p, b, c), bag(p, d, a)} | {u & v for u, v in pairwise(path)})
        assert not remove & (clip.keys() | absorb.keys())
        for G in sorted(self.S):
            if G in remove:
                continue
            L = [tuple(i for i in f if i not in clip[G]) for f in self.S[G]]
            L = [f for f in L if len(f) >= 3]
            need = {x for _, _, cs in absorb[G] for x in cs}
            cuts = set(self.diags[G])
            for e in sorted(cuts, key=sorted):
                if all(any(x in y for y in cuts - {e}) for x in need):
                    cuts.remove(e)
            assert all(any(x in y for y in cuts) for x in need)
            joined = 0
            for part in segments(L, cuts):
                sides = set(edges(border(part)))
                for e, f, _ in absorb[G]:
                    if e in sides:
                        part.append(f)
                        joined += 1
                R = border(part)
                assert self.can(R)
                marks = {e | {p} for e in edges(R) if len({C[x] for x in e}) == 2}
                add(*self.g.tree(part, p, marks))
            assert joined == len(absorb[G])
        return mesh, active


def exceptional(g, F, N, V, p):
    inside = sorted(V - {a for f in F if p in f for a in f})
    return [
        a
        for a in inside
        if len(N[a]) == 4
        and sum(g.det(p, a, u, v) == 0 for u, v in combinations(N[a], 2)) == 2
    ]


def construct(points, marks=(), *, apex=None, seed=0):
    """Return vertex sets of cells and selected triangular faces, plus an event log."""
    if not __debug__:
        raise RuntimeError("replay requires assertions")
    g = Geometry(points)
    V = frozenset(range(len(points)))
    marks = list(marks)
    if len(marks) != len(set(marks)):
        raise ValueError("repeated mark")
    marks = set(marks)
    peeled = []
    while True:
        F, N = g.facets(V)
        x = next((v for v in sorted(V) if len(N[v]) == 3), None)
        pairs = [
            bag(a, b)
            for a, b in combinations(sorted(V), 2)
            if not any(a in f and b in f for f in F)
        ]
        if x is None:
            break
        if marks or apex is not None:
            raise ValueError(
                "the marked or fixed-pole version assumes minimum degree at least four"
            )
        if not pairs:
            p = min(V)
            pair = None
            if peeled:
                # The apex added on the last step exposes a noncofacial pair.
                x, f, r = peeled.pop()
                assert r is not None and r not in f
                p = r
                pair = (f | {p}, f | {x})
            cells = [t | {p} for B in g.base(F, p) for t in fan(B)]
            mesh, active = g.seed(cells, pair)
            g.attach(mesh, active, set(cells) - (set(pair) if pair else mesh))
            for x, f, _ in reversed(peeled):
                g.attach(mesh, active, [f | {x}])
            return mesh, active, g.log
        r = next((only(e - {x}) for e in pairs if x in e), None)
        peeled.append((x, frozenset(N[x]), r))
        V -= {x}
    if len(marks) % 2 or not marks <= {frozenset(f) for f in F if len(f) == 3}:
        raise ValueError("use an even set of triangular facets")
    p = next(
        (
            v
            for v in sorted(V)
            if (apex is None or apex == v)
            and all(v in f for f in marks)
            and len(exceptional(g, F, N, V, v)) <= 1
        ),
        None,
    )
    if p is None:
        raise ValueError("no requested pole with at most one exceptional site")
    g.log.append("apex" + str(p))
    L = g.base(F, p)
    R = border(L)
    color_at = {R[0]: 0}
    for a, b in zip(R, R[1:] + R[:1]):
        bit = color_at[a] ^ int(bag(a, b, p) in marks)
        assert color_at.setdefault(b, bit) == bit
    cuts = {e for e, rows in index(L).items() if len(rows) == 2 and e <= color_at.keys()}
    mesh, active, pending = set(), set(), set()
    for K in segments(L, cuts):
        disk = Disk(g, p, K, color_at, seed=seed)
        if not disk.inner:
            (A,) = K
            ports = {e | {p} for e in edges(A) if len({color_at[x] for x in e}) == 2}
            if not ports:
                pending.update(t | {p} for t in fan(A))
                continue
            w, m = g.tree(K, p, ports)
        else:
            w, m = disk.fill()
        mesh.update(w)
        active.update(m)
    assert mesh
    g.attach(mesh, active, pending)
    for x, f, _ in reversed(peeled):
        g.attach(mesh, active, [f | {x}])
    return mesh, active, g.log


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("points", type=Path)
    args.add_argument("--out", type=Path)
    args.add_argument("--seed", type=int, default=0)
    opt = args.parse_args()
    data = json.loads(opt.points.read_text())
    cells, active, events = construct(
        read_points(data["vertices"]),
        [frozenset(f) for f in data.get("marks", [])],
        apex=data.get("apex"),
        seed=opt.seed,
    )
    out = {
        "cells": sorted(map(sorted, cells)),
        "selected": sorted(map(sorted, active)),
        "events": events,
    }
    if opt.out:
        opt.out.write_text(json.dumps(out, indent=2) + "\n")
    else:
        print(json.dumps(out))


if __name__ == "__main__":
    main()
