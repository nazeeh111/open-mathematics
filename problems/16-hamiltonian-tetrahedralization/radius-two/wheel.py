"""Exact examples for the exceptional wheel in the radius-two construction.

Run python3 -B wheel.py with Python 3.10 or later, assertions enabled.
Option --orders also prints the resulting paths through the three-dimensional
hulls. Only integer arithmetic and exact rational volumes are used.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import prod
import sys

assert __debug__, "Run without -O"
stats = Counter()
key = frozenset


def cells(words):
    return tuple(key(w) for w in words.split())


def display(order):
    return " ".join("".join(sorted(t)) for t in order)


def det(u, v, w, z):
    """Four homogeneous rows, expanded in column 1."""
    def minor(i, j, k):
        _, a, b, c = i
        _, d, e, f = j
        _, g, h, l = k
        return a*(e*l-f*h)-b*(d*l-f*g)+c*(d*h-e*g)
    return (u[0]*minor(v, w, z)-v[0]*minor(u, w, z) +
            w[0]*minor(u, v, z)-z[0]*minor(u, v, w))


class Hull:
    """Independent geometric checks of vertex status, supports and meshes."""

    def __init__(self, coords, names):
        self.points = {n: coords[n] for n in names}
        self.vertices = key(names)
        assert all(z[3] > 0 and all(type(x) is int for x in z)
                   for z in self.points.values())
        self.facets = set()
        for side in combinations(names, 3):
            values = {v: self.det(*side, v) for v in names}
            assert any(values.values())
            if not min(values.values()) < 0 < max(values.values()):
                self.facets.add(key(x for x in names if values[x] == 0))
        for x in names:
            assert key.intersection(*(f for f in self.facets if x in f)) == {x}
        self.edges = {key(e) for e in combinations(names, 2)
                      if sum(key(e) <= f for f in self.facets) >= 2}
        self.volume = Fraction(0)
        # Fan each supporting polygon from its least label and cone those
        # triangles to a single fixed vertex off the polygon.
        origin = min(names)
        for f in self.facets:
            if origin not in f:
                for e in self.edges:
                    if e <= f and min(f) not in e:
                        self.volume += self.size(e | {origin, min(f)})
        # List all minimally dependent subsets. Opposite sign classes give
        # pairs of disjoint simplices whose relative interiors intersect.
        self.conflicts = set()
        for n in (4, 5):
            for S in combinations(names, n):
                extra = ()
                if n == 4:
                    if self.det(*S):
                        continue
                    extra = (next(v for v in names if self.det(*S[:3], v)),)
                weights = [(-1)**i*self.det(*(S[:i]+S[i+1:]+extra))
                           for i in range(n)]
                if 0 in weights:
                    continue
                A = key(v for v, t in zip(S, weights) if t > 0)
                B = key(v for v, t in zip(S, weights) if t < 0)
                assert len(A) >= 2 and len(B) >= 2
                self.conflicts.add((A, B))
        stats["hulls"] += 1

    def det(self, *names):
        return det(*(self.points[v] for v in names))

    def size(self, t):
        assert len(t) == 4
        return Fraction(abs(self.det(*t)), prod(self.points[v][3] for v in t))

    def crosses(self, segment, simplex):
        s, t = key(segment), key(simplex)
        return (s, t) in self.conflicts or (t, s) in self.conflicts

    def graph(self, minimum):
        neighbors = {x: {v for v in self.vertices if key((x, v)) in self.edges}
                     for x in self.vertices}
        assert min(map(len, neighbors.values())) >= minimum
        assert self.vertices == {"p"} | neighbors["p"] | set().union(
            *(neighbors[v] for v in neighbors["p"]))
        return neighbors

    def mesh(self, mesh):
        assert len(mesh) == len(set(mesh))
        assert key.union(*mesh) == self.vertices
        assert all(self.size(t) > 0 for t in mesh)
        assert sum(map(self.size, mesh)) == self.volume
        faces = Counter(key(s) for t in mesh for s in combinations(t, 3))
        assert set(faces.values()) <= {1, 2}
        boundary = {f for f, n in faces.items() if n == 1}
        assert len(boundary) == 2*len(self.vertices)-4
        assert all(any(f <= g for g in self.facets) for f in boundary)
        subfaces = set(faces) | {key(e) for t in mesh for e in combinations(t, 2)}
        assert not any(a in subfaces and b in subfaces for a, b in self.conflicts)
        stats["meshes"] += 1
        stats["circuit tests"] += len(self.conflicts)
        return boundary


def walk(order, first=None, last=None, cycle=False):
    assert len(order) == len(set(order)) and order
    assert all(len(s & t) == 3 for s, t in zip(order, order[1:]+order[:int(cycle)]))
    if cycle:
        assert len(order) >= 3
    else:
        for face, end in [(first, order[0]), (last, order[-1])]:
            assert key(face) < end and sum(key(face) < t for t in order) == 1


def points(m, mirror, aligned):
    # m/20 is 11/20 for a switched child and 3/4 for a strict child.
    # The two reflected positions interchange the roles of p and a.
    P = dict(p=(1, 0, 0, 1), a=(0, 1, 0, 1), c=(0, 0, 1, 1),
             t=(0, 0, -1, 1), g=(1, 1, 1, 2),
             q=(-1, 0, 0, 1), v=(m, -2, 0, 20),
             b=(2, 7, 1, 8) if aligned else (18, 27, 5, 40),
             r=(9, 30, 10, 39), y=(30, 9, 10, 39))
    if mirror:
        P.update(q=(-2, m, 0, 20), v=(0, -1, 0, 1))
    return P


def validate_input(P, aligned):
    Q = Hull(P, "pactqv")
    W = Hull(P, "pactqvg")
    K = Hull(P, "pactqvgb")
    R = Hull(P, "pacgbry")
    H = Hull(P, "pactqvgbry")
    F = key("pac")
    assert F in Q.facets and F in R.facets
    assert Q.facets == set(cells("pac pat pvc pvt qac qat qvc qvt"))
    assert R.facets == set(cells("pac pab acr abr cgr bgr cpy bpy cgy bgy"))
    assert H.facets == (Q.facets | R.facets | {key("patb")}) - set(cells("pat pab pac"))
    assert all(f in W.facets for f in cells("gpc gpa gac"))
    # The stack is strict at every facet, including the eventual flat support.
    for f in Q.facets:
        tip = next(iter(Q.vertices - f))
        expr = W.det(*f, "g")*W.det(*f, tip)
        assert expr < 0 if f == F else expr > 0
    for f in W.facets:
        tip = next(iter(W.vertices - f))
        expr = K.det(*f, "b")*K.det(*f, tip)
        if f == key("gpa"):
            assert expr < 0
        elif f == key("pat") or (f == key("gca") and aligned):
            assert expr == 0
        else:
            assert expr > 0
    Q.graph(4)
    neighbors = H.graph(4)
    assert neighbors["p"] == set("ctvby")
    green = key.union(*(f for f in H.facets if "p" in f))-{"p"}
    assert green == set("actvby")
    rim_edges = set(cells("cy yb ba at tv vc"))
    assert {e for e in H.edges if e <= green} == rim_edges | {key("ac")}
    assert key("pa") not in H.edges and key("pa") in Q.edges
    assert all(key(e) in H.edges for e in ("pc", "ac", "rg"))
    assert H.crosses("cb", "ga" if aligned else "gpa")
    assert H.crosses("bt", "pa")
    return Q, W, K, R, H


U, V, L0, L1, E0, E1 = cells("gpca gpab grac grab ygpc ygpb")
cones = cells("gpat gpvt gpvc gqac gqat gqvc gqvt")
lower = (L0, L1)
outside = (E0, E1)
wheel = (U, V, L0, L1)


def risky_move(Q, W, K, R, H, aligned):
    """Check why the direct change would leave a coplanar stacking tip."""
    child = cells("pqac pqat pqvc pqvt")
    Q.mesh(child)
    W.mesh(child+(U,))
    # T = U cannot occur in the marked or closed route: it would own
    # both end triangles, and would have just one internal neighbor.
    assert key("gpc") < U and key("gca") < U
    assert sum(len(t & U) == 3 for t in child) == 1
    K.mesh(child+(U, V))
    R.mesh(wheel+outside)
    original = H.mesh(child+wheel+outside)
    new = (cells("pgcb pacb rgcb racb") if aligned else
           cells("pgcb pacb gacb")+lower)
    R.mesh(new+outside)
    assert H.mesh(child+new+outside) == original
    assert key("pacb") in new and key("patb") in H.facets
    assert H.det("p", "a", "t", "b") == 0


def previous(m, mirror, shift, cycle):
    """Explicit traversals of W, with one monitored face gpa."""
    if not shift:
        if not cycle:
            return cells("cgpv gptv agpt agqt gqtv cgqv acgq")
        if mirror:
            return cells("agpt gptv cgpv cgqv acgq agqv aqtv agtv")
        return cells("agpt agqt acgq cgqv cgpv gpqv pqtv gpqt")
    if mirror:
        if m == 11:
            return (cells("agpq acgq cgqv cgpv gpqv pqtv apqt") if cycle
                    else cells("cgpv cgqv gpqv pqtv apqt agpq acgq"))
        return (cells("agpq acgq cgqv cgpv gptv gqtv gpqt apqt") if cycle
                else cells("cgpv cgqv gqtv gptv gpqt apqt agpq acgq"))
    if m == 11:
        return (cells("agpv cgpv cgqv acgq agqv aqtv aptv") if cycle
                else cells("cgpv agpv aptv aqtv agqv cgqv acgq"))
    return (cells("agpv cgpv cgqv acgq agqt gqtv agtv aptv") if cycle
            else cells("cgpv agpv aptv agtv agqt gqtv cgqv acgq"))


def replace_terminal(K, order, shift, cycle):
    """Absorb V, retaining either the old marks or the two new marks."""
    T, = [t for t in order if key("gpa") < t]
    z, = T - key("gpa")
    assert z in "tqv"
    assert not K.crosses("b"+z, "ga")
    assert not K.crosses("b"+z, "gp")
    assert (z != "t") == shift
    assert K.crosses("b"+z, "gpa" if shift else "pa")
    i = order.index(T)
    left, right = order[i-1], order[(i+1) % len(order)]
    labels = [(T & s)-{z} for s in (left, right)]
    assert len(set(labels)) == 2
    assert (key("pa") in labels) == shift
    assert any(key(z+"pa") <= f for f in K.facets) == (not shift)
    all_labels = set(cells("gp ga pa" if shift else "gp ga"))
    assert set(labels) <= all_labels

    def new(e):
        return e | {"b", z}

    if not cycle:
        assert 0 < i < len(order)-1
        middle = tuple(new(e) for e in all_labels - set(labels))
        return order[:i]+(new(labels[0]),)+middle+(new(labels[1]),)+order[i+1:]

    # Delete T. The first label must be gp or ga. With a strict hit
    # put pa last so that the remaining label is free for the exit.
    opened = order[i+1:]+order[:i]
    start, stop = labels[::-1]
    if start == key("pa"):
        start, stop = stop, start
        opened = opened[::-1]
    answer = (new(start),)+opened+(new(stop),)
    if shift:
        assert stop == key("pa")
        missing, = all_labels - {start, stop}
        answer += (new(missing),)
        stats["strict return "+display([start])] += 1
    return answer if start == key("gp") else answer[::-1]


def verify(W, K, H, m, mirror, aligned, shift, cycle, show):
    old = previous(m, mirror, shift, cycle)
    walk(old, "gpc", "gca", cycle=cycle)
    W.mesh(old)
    if shift:
        target = "pq" if mirror else "av"
        seam = ("gat" if mirror else "gpt") if m == 15 else "gt"
        assert W.crosses(target, seam)
        assert {t for t in cones if key(seam) <= t} == set(cones) - set(old)
        assert {t for t in old if key(target) <= t} == set(old) - set(cones)
    elif cycle:
        # A strict move on the other two sectors creates a closed walk.
        target, seam = ("av", "gqt") if mirror else ("pq", "gvt")
        assert W.crosses(target, seam)
        assert {t for t in cones if key(seam) <= t} == set(cones) - set(old)
        assert {t for t in old if key(target) <= t} == set(old) - set(cones)
    else:
        assert set(old) == set(cones)
    full_before = H.mesh(old+(V,)+lower+outside)
    upper = replace_terminal(K, old, shift, cycle)
    K.mesh(upper)
    upper_faces = ("gpb", "gab") if cycle else ("gpc", "gca")
    walk(upper, *upper_faces)
    if cycle:
        order = outside+upper+lower[::-1]
        start, end = "ycg", "grc"
    else:
        order = outside[::-1]+upper+lower
        start, end = "ybg", "grb"
    walk(order, start, end)
    full_after = H.mesh(order)
    if shift:
        assert full_before == full_after
    else:
        assert full_before - full_after == set(cells("pat pab"))
        assert full_after - full_before == set(cells("ptb atb"))
    stats["orders"] += 1
    stats["cells traversed"] += len(order)
    if show:
        print(m, "mirror" if mirror else "direct", "aligned" if aligned else "strict",
              "shifted" if shift else "original tip", "cycle" if cycle else "marks",
              start, display(order), end)


if __name__ == "__main__":
    assert sys.argv[1:] in ([], ["--orders"])
    for j in (11, 15):
        for reflect in (False, True):
            for align in (False, True):
                coords = points(j, reflect, align)
                Q, W, K, R, H = validate_input(coords, align)
                risky_move(Q, W, K, R, H, align)
                W.mesh(cones)
                for move in (False, True):
                    for use_cycle in (False, True):
                        verify(W, K, H, j, reflect, align, move, use_cycle, bool(sys.argv[1:]))
    assert stats["orders"] == 32 and stats["cells traversed"] == 416
    assert stats["strict return ag"] == stats["strict return gp"] == 4
    print("Eight exact ten-vertex hulls, minimum true degree four.")
    for name, n in sorted(stats.items()):
        print(name, n)
