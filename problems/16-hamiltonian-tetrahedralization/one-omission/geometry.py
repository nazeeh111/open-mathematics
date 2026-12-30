#!/usr/bin/env python3
"""Realize a five-connected example exactly and check a shortest deletion."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm

from check import GAP, build, edge, incidence, triangle

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def det3(a, b, c):
    i, j, k = a
    x, y, z = b
    u, v, w = c
    return i*(y*w-z*v) - j*(x*w-z*u) + k*(x*v-y*u)


def plane(a, b, c):
    """Cofactors of the last row in an oriented homogeneous determinant."""
    def minor(i):
        return det3(*(q[:i] + q[i+1:] for q in (a, b, c)))
    return -minor(0), minor(1), -minor(2), minor(3)


def dot(u, v):
    return sum(a*b for a, b in zip(u, v))


def primitive(row):
    d = gcd(*row)
    return tuple(a // d for a in row)


def harmonic(G, k, h=None):
    medium = set(map(frozenset, ("ab", "bc", "ca")))
    if h is None:
        # The fourteen-vertex test for arbitrary prescribed owners.
        rim = dict(zip("khilt", ((-100, -100), (-1, 100), (0, 101), (1, 100), (100, -100))))
        colors = dict(zip(rim, "caaab"))
        paths = [list(s) for s in ("ai", "bmt", "cjk")]
    else:
        # Choose the degree-five apex in region Z.
        order = ["Zf", "Zg", "Zl", "Zw", "Zr"]
        values = [-41, -40, 0, 1, 40]
        colors = dict(zip(order, "bbcca"))
        # Shortest b-to-Zf path with no other corners or rim vertices.
        queue = ["b"]
        routes = {"b": ["b"]}
        for x in queue:
            for y in sorted(G[x] - GAP - {"p", "Zw", "Zg", "Zl", "Zr"}):
                if y not in routes:
                    routes[y] = routes[x]+[y]
                    queue.append(y)
        paths = [["a", "Zr"], routes["Zf"], ["c", "Zl"]]
        D = lcm(*(400+t*t for t in values))
        rim = {v: ((400-t*t)*(D//(400+t*t)), 40*t*(D//(400+t*t)))
               for v, t in zip(order, values)}
    assert G["p"] == set(rim)
    assert len(set().union(*paths)) == sum(map(len, paths))
    roots = {v: v for v in rim}
    forest = set()
    for path in paths:
        assert path[0] == colors[path[-1]] and set(path[:-1]).isdisjoint(rim)
        medium.add(edge(*path[:2]))
        for v, w in zip(path[1:], path[2:]):
            roots[v] = path[-1]
            forest.add(edge(v, w))
    queue = sorted(roots)
    for v in queue:
        for w in sorted(G[v] - GAP - {"p"}):
            if w not in roots:
                roots[w] = roots[v]
                queue.append(w)
                forest.add(edge(v, w))
    assert set(roots) == G.keys() - GAP - {"p"}
    weights = {edge(v, w): 1 for v in G if v != "p" for w in G[v] - {"p"}}
    assert forest | medium <= weights.keys() and forest.isdisjoint(medium)
    for e in forest:
        weights[e] = k*k
    for e in medium:
        weights[e] = k

    # Bareiss elimination followed by rational back substitution.
    sites = sorted(G.keys() - {"p"} - rim.keys())
    n = len(sites)
    rows = []
    for v in sites:
        W = {w: weights[edge(v, w)] for w in G[v]}
        rows.append([sum(W.values()) if v == w else -W.get(w, 0) for w in sites]
                    + [sum(W.get(w, 0)*xy[j] for w, xy in rim.items()) for j in (0, 1)])
    last = 1
    for i, row in enumerate(rows):
        h = row[i]
        assert h > 0
        for below in rows[i+1:]:
            q = below[i]
            for j in range(i+1, n+2):
                y, rem = divmod(h*below[j] - q*row[j], last)
                assert rem == 0
                below[j] = y
            below[i] = 0
        last = h
    points = {v: tuple(map(Fraction, xy)) for v, xy in rim.items()}
    for i in range(n-1, -1, -1):
        row = rows[i]
        points[sites[i]] = tuple(
            Fraction(row[n+j] - sum(row[l]*points[sites[l]][j] for l in range(i+1, n)
                                    if row[l]), row[i]) for j in (0, 1))
    den = lcm(*(x.denominator for pt in points.values() for x in pt))
    points = {v: tuple(int(x*den) for x in xy) for v, xy in points.items()}
    for v in sites:
        for j in (0, 1):
            assert not sum(weights[edge(v, w)]*(points[v][j] - points[w][j]) for w in G[v])
    labels = {v: colors[x] for v, x in roots.items()}
    return points, weights, labels


def spatial(disk, pts, weights):
    # At every crossed edge take the plane increment positive on the new side.
    I = incidence(disk)
    height = {}
    affine = {GAP: (0, 0, 0)}
    todo = [GAP]
    for f in todo:
        for v in f:
            value = dot(affine[f], (*pts[v], 1))
            assert height.setdefault(v, value) == value
        for pair in combinations(sorted(f), 2):
            e = frozenset(pair)
            if len(I[e]) == 1:
                continue
            g, = set(I[e]) - {f}
            u, = g - e
            v, = f - e
            (a, b), (c, d) = (pts[x] for x in pair)
            line = (b-d, c-a, a*d-b*c)
            z = dot(line, (*pts[u], 1))
            assert z*dot(line, (*pts[v], 1)) < 0
            w = weights[e] * (1 if z > 0 else -1)
            new = tuple(i+w*j for i, j in zip(affine[f], line))
            if g not in affine:
                todo.append(g)
                affine[g] = new
            assert affine[g] == new
    assert set(affine) == disk
    boost = max(height.values()) + 1
    assert min(height.values()) == 0
    rows = {v: primitive((*pts[v], 1, boost + height[v])) for v in pts}
    rows["p"] = (0, 0, 0, 1)
    return rows


def area(P, x, y, z):
    return det3(P[x][:3], P[y][:3], P[z][:3])


def check_labels(P, labels):
    d = area(P, "a", "b", "c")
    for v, root in labels.items():
        for x, y, z in ("abc", "bca", "cab"):
            value = d*area(P, y, z, v)
            assert value > 0 if root == x else value < 0


def supports(F, P):
    assert all(q[3] > 0 for q in P.values())
    assert P["p"][:3] == (0, 0, 0)
    assert all(q[2] > 0 for v, q in P.items() if v != "p")
    for f in F:
        coeffs = plane(*(P[x] for x in sorted(f)))
        vals = [dot(q, coeffs) for v, q in P.items() if v not in f]
        assert min(vals) > 0 or max(vals) < 0, f


def perturb(P, F, labels):
    def prime(m):
        return m >= 2 and all(m % x for x in range(2, isqrt(m)+1))
    ell = len(P)+1
    while not prime(ell):
        ell += 1
    # Start with a large multiple, double its bit size if needed.
    bits = max(abs(z).bit_length() for row in P.values() for z in row)
    order = ["p"] + sorted(P.keys()-{"p"})
    while True:
        m = ell << bits
        result = {}
        for t, v in enumerate(order):
            delta = (t, t*t, t**3, 1-t**3)
            q = tuple(x*m+y for x, y in zip(P[v], delta))
            assert (q[3]+q[2]) % ell == 1
            assert tuple(x % ell for x in q[:3]) == tuple(x % ell for x in delta[:3])
            result[v] = q
        try:
            check_labels(result, labels)
            supports(F, result)
        except AssertionError:
            bits *= 2
            continue
        return result, ell


def orientation(P, i, j, k, v):
    return dot(plane(P[i], P[j], P[k]), P[v])


def pierces(P, x, y, a, b, c):
    if orientation(P, a, b, c, x)*orientation(P, a, b, c, y) >= 0:
        return False
    sides = [orientation(P, x, y, i, j) for i, j in ((a, b), (b, c), (c, a))]
    return min(sides) > 0 or max(sides) < 0


def check_radial_tests(P, labels):
    for v, owner in labels.items():
        for x, y, z in ("abc", "bca", "cab"):
            assert not pierces(P, v, x, "p", y, z)
            assert pierces(P, "p", x, v, y, z) == (x == owner)


def delete(P, disk, x):
    """Trim ears and finally remove px. Every local move gets a strict 3D test."""
    link = defaultdict(set)
    for f in disk:
        if x in f:
            i, j = f - {x}
            link[i].add(j)
            link[j].add(i)
    assert all(len(N) == 2 for N in link.values())
    ring = [min(link)]
    while len(ring) < len(link):
        ring.append(min(link[ring[-1]] - set(ring)))
    assert ring[0] in link[ring[-1]]
    if area(P, x, ring[0], ring[1]) < 0:
        ring.reverse()
    d = len(ring)
    original = {f | {"p"} for f in disk}
    cells = original.copy()
    central = GAP | {"p"}
    steps = 0

    def flip(i, j, a, b, c, forward):
        nonlocal steps
        assert pierces(P, i, j, a, b, c)
        side = triangle(a, b, c)
        two = {side | {i}, side | {j}}
        three = {edge(i, j) | e for e in (edge(a, b), edge(a, c), edge(b, c))}
        old, new = (two, three) if forward else (three, two)
        assert old <= cells and new.isdisjoint(cells)
        cells.difference_update(old)
        cells.update(new)
        steps += 1
        assert (central in cells) == forward

    while len(ring) > 3:
        for pos, j in enumerate(ring):
            i, k = ring[pos-1], ring[(pos+1) % len(ring)]
            if area(P, i, j, k) < 0 or area(P, x, i, k) < 0:
                continue
            if any(min(area(P, i, j, u), area(P, j, k, u), area(P, k, i, u)) > 0
                   for u in ring if u not in (i, j, k)):
                continue
            flip(i, k, "p", x, j, True)
            ring.pop(pos)
            break
        else:
            raise AssertionError("No ear found")
    flip("p", x, *ring, False)
    assert original - cells == {t for t in original if x in t}
    assert steps == d-2 and all({"p", x} - t for t in cells)
    return d, steps


def realize(n):
    assert n >= 33
    h, offset = divmod(n-6, 9)
    odd = offset < 4
    extra = offset if odd else offset-4
    F, disk, G = build(h, odd, extra)
    k = 100
    for _ in range(10):
        points, W, labels = harmonic(G, k, h)
        flat = {v: (*xy, 1, 1) for v, xy in points.items()}
        try:
            check_labels(flat, labels)
        except AssertionError:
            k *= 10
            continue
        break
    else:
        raise RuntimeError("Need larger weights for this numerical test")
    P = spatial(disk, points, W)
    supports(F, P)
    check_labels(P, labels)
    P, ell = perturb(P, F, labels)
    check_radial_tests(P, labels)
    for x in "abc":
        lost, steps = delete(P, disk, x)
        assert lost == (2*n+16)//9 and steps == lost-2
    print(f"apex degree={len(G['p'])}  weights 1,{k},{k*k}  prime={ell}  "
          f"sites checked={len(labels)}  loss={lost}  flips={steps}")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="*", default=[64, 69])
    args = parser.parse_args()
    for n in args.n:
        realize(n)
