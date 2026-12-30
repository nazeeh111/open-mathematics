"""Check one-change obstructions and exact apex transitions at marked openings in odd strips.

Usage: python3 -B check-transitions.py CATALOGUE [--mesh] [--list]
Read empty.txt and transitions.json beside this file. The only other input is the catalogue.
All support tests and all path checks are exact. --mesh also checks volumes
and every pair of actual tetrahedra at the two endpoints and the wall.
"""

import json
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import combinations, pairwise
from math import comb, prod
from pathlib import Path

if not __debug__:
    raise SystemExit("Run with Python assertions enabled.")
H = 1 << 20
S = 1 << 15
P = -1


def only(seq):
    (x,) = seq
    return x


def sphere(graph):
    n = len(graph)
    labels = {}
    edges = []
    for i, row in enumerate(graph):
        assert len(set(row)) == len(row) == 3 and i not in row
        for j in row:
            assert 0 <= j < n and i in graph[j]
            if i < j:
                edges.append((i, j))
            if (i, j) in labels:
                continue
            s = len(set(labels.values()))
            t, u = i, j
            while (t, u) not in labels:
                labels[t, u] = s
                v = graph[u][(graph[u].index(t) + 1) % 3]
                t, u = u, v
            assert (t, u) == (i, j)
    T = [frozenset(labels[i, j] for j in row) for i, row in enumerate(graph)]
    assert len(set(labels.values())) == n // 2 + 2
    assert len(set(T)) == n and all(len(t) == 3 for t in T)
    assert all(sum(v in t for t in T) >= 4 for v in range(n // 2 + 2))
    sides = [T[i] & T[j] for i, j in edges]
    assert len(set(sides)) == len(edges) == 3 * n // 2 and all(len(e) == 2 for e in sides)
    assert set(sides) == {frozenset(p) for t in T for p in combinations(t, 2)}
    return T, edges, sides


def expand(graph, number, k, f):
    """First old node is upper left. The upper predecessor is its left port."""
    n = len(graph)
    _, links, _ = sphere(graph)
    assert 0 <= number < len(links) and k >= 3 and k % 2
    i, j = links[number]
    strip = [(i, j)] + [(n + 2 * t, n + 2 * t + 1) for t in range(k - 1)]
    assert f in set().union(*strip)
    out = [list(row) for row in graph] + [[None] * 3 for _ in range(2 * k - 2)]
    for r, d in [(0, 1), (1, -1)]:
        first, opposite = strip[0][r], strip[0][1 - r]
        place = graph[first].index(opposite)
        lp, rp = (place - d) % 3, (place + d) % 3
        a, b = graph[first][lp], graph[first][rp]
        out[b][out[b].index(first)] = strip[-1][r]
        for t, (up, down) in enumerate(strip):
            node = strip[t][r]
            out[node][lp] = a if not t else strip[t - 1][r]
            out[node][place] = strip[t][1 - r]
            out[node][rp] = b if t == k - 1 else strip[t + 1][r]
    return out


def census(graph, f, count):
    """Spanning degree-two subgraphs correspond to a perfect matching on
    the degree-three nodes. Test connectivity by following the component of f.
    """
    n = len(graph)
    neighbors = [sum(1 << v for v in row) for row in graph]
    xors = [a ^ b ^ c for a, b, c in graph]
    mate = [-1] * n
    holes = {v: set() for v in graph[f]}

    # Every residual degree-two node has its missing incident edge fixed.
    # On reaching a perfect matching, follow the cycle at the marked node.
    def visit(todo):
        nonlocal total, connected
        if not todo:
            total += 1
            a, b, _ = graph[f]
            prev, here = f, b if mate[f] == a else a
            length = 1
            while here != f:
                # XOR cancels the incoming neighbor and the unused neighbor.
                prev, here = here, prev ^ xors[here] ^ mate[here]
                length += 1
            if length == goal:
                connected += 1
                if h != -1:
                    holes[mate[f]].add(h)
            return
        best = 4
        untried = todo
        while untried:
            pivot = untried & -untried
            untried -= pivot
            v = pivot.bit_length() - 1
            options = neighbors[v] & todo
            score = options.bit_count()
            if score < best:
                best = score
                u, ways = v, options
                if score <= 1:
                    break
        while ways:
            partner = ways & -ways
            ways -= partner
            v = partner.bit_length() - 1
            mate[u] = v
            mate[v] = u
            visit(todo ^ (1 << u) ^ partner)

    full = (1 << n) - 1
    for h in range(-1, n):
        if h == f:
            continue
        goal = n - int(h != -1)
        total = connected = 0
        todo = full
        if h != -1:
            todo ^= (1 << h) | neighbors[h]
            for v in graph[h]:
                mate[v] = h
        visit(todo)
        if h == -1:
            assert connected == 0
            count["full matchings"] += total
        else:
            count["deletion matchings"] += total
            count["one-omission cycles"] += connected
    return holes


def normal(A, B, C):
    """Four cofactors of a homogeneous fourth row."""
    a, b, c, d = A
    e, f, g, h = B
    i, j, k, l = C
    ab = a * f - b * e
    ac = a * g - c * e
    ad = a * h - d * e
    bc = b * g - c * f
    bd = b * h - d * f
    cd = c * h - d * g
    return (
        -bc * l + bd * k - cd * j,
        ac * l - ad * k + cd * i,
        -ab * l + ad * j - bd * i,
        ab * k - ac * j + bc * i,
    )


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2] + u[3] * v[3]


def det(X, labels):
    a, b, c, d = labels
    return dot(normal(X[a], X[b], X[c]), X[d])


def geometry(entry, T, edges, sides, f, candidates, count):
    cap = entry["cap"]
    m = len(cap)
    assert len(T) == 2 * m - 4 and all(
        len(row) == 3 and all(type(c) == int for c in row) for row in cap
    )
    assert all(h < H for x, y, h in cap)
    Q = {i: (x, y, 1, H - h) for i, (x, y, h) in enumerate(cap)}
    apex = {t: (t, 0, 0, S) for t in (-1, 0, 1)}
    # All determinants involving p are affine in its scalar parameter.
    walls = []
    for tri in combinations(range(m), 3):
        plane = normal(*(Q[v] for v in tri))
        assert all(dot(plane, Q[v]) != 0 for v in range(tri[-1] + 1, m))
        left, right = dot(plane, apex[-1]), dot(plane, apex[1])
        assert left and right
        if left * right < 0:
            assert left + right == 0
            walls.append(frozenset(tri))
    count["quadruples"] += comb(m + 1, 4)
    a, x, b = entry["aligned"]
    assert walls == [frozenset((a, x, b))]
    assert x not in T[f] and sum(x in t for t in T) >= 5
    for i, tri in enumerate(T):
        plane = normal(*(Q[v] for v in tri))
        old = [dot(plane, Q[v]) for v in Q if v not in tri]
        assert min(old) > 0 or max(old) < 0
        for pt in apex.values():
            side = dot(plane, pt)
            assert side and (old[0] * side < 0) == (i == f)
    extra = sides.index(frozenset(entry["free"]))
    assert extra in candidates and x in sides[extra]
    i, j = edges[extra]
    assert T[i] ^ T[j] == {a, b}

    def area(A, B, C):
        return (B[0] - A[0]) * (C[1] - A[1]) - (B[1] - A[1]) * (C[0] - A[0])

    free = {}
    for t in [-1, 0, 1]:
        # Project at unit depth and drop the common translation.
        q = [(S * u + t * h, S * v) for u, v, h in cap]
        if t == 0:
            assert not area(q[a], q[x], q[b])
            assert sum((q[x][j] - q[a][j]) * (q[x][j] - q[b][j]) for j in [0, 1]) < 0
        free[t] = set()
        for e, (i, j) in enumerate(edges):
            if f in (i, j):
                continue
            u, v = sides[e]
            c, d = T[i] ^ T[j]
            assert area(q[u], q[v], q[c]) * area(q[u], q[v], q[d]) < 0
            test = area(q[c], q[d], q[u]) * area(q[c], q[d], q[v])
            if t:
                assert test
            if test < 0:
                free[t].add(e)
        assert free[t] & candidates == ({extra} if t > 0 else set())
    assert free[-1] == free[0] and free[1] == free[0] | {extra}
    return {t: {**Q, P: pt} for t, pt in apex.items()}, free, extra


def volume(X, cells):
    return sum(Fraction(abs(det(X, c)), prod(X[v][3] for v in c)) for c in cells)


def intersections(X, old, cells, count):
    """Each extreme point of a tetrahedron intersection is a cell vertex
    or an edge-face hit. Test each edge in both clipping directions.
    """
    assert volume(X, old) == volume(X, cells)
    halfspaces = {}
    for cell in cells:
        row = []
        for v in cell:
            form = normal(*(X[u] for u in cell if u != v))
            denom = dot(form, X[v])
            assert denom
            row.append({u: (1 if denom > 0 else -1) * dot(form, p) for u, p in X.items()})
        halfspaces[cell] = row

    def check(A, B):
        margins = halfspaces[B]
        assert all(any(line[v] < 0 for line in margins) for v in A - B)
        for u, v in combinations(A, 2):
            if u in B and v in B:
                continue
            low, ld, high, hd = 0, 1, 1, 1
            for line in margins:
                a, b = line[u], line[v]
                if a >= 0 and b >= 0:
                    continue
                if a <= 0 and b <= 0:
                    break
                if a < 0:
                    if -a * ld > low * (b - a):
                        low, ld = -a, b - a
                elif a * hd < high * (a - b):
                    high, hd = a, a - b
                if low * hd > high * ld:
                    break
            else:
                raise AssertionError(("non-face intersection", A, B, u, v))

    for A, B in combinations(cells, 2):
        check(A, B)
        check(B, A)
        count["mesh pairs"] += 1
    count["meshes"] += 1


def paths(graph, T, edges, sides, f, X, free, moves, words, count, mesh):
    assert len(moves) == len(set(moves)) and set(moves) <= free
    old = {t | {P} for i, t in enumerate(T) if i != f}
    cells = set(old)
    touched = {}
    for e in moves:
        i, j = edges[e]
        assert i not in touched and j not in touched
        touched[i] = touched[j] = e
        u, v = sides[e]
        c, d = T[i] ^ T[j]
        five = [P, u, v, c, d]
        # The two opposite tips pierce the relative interior of Puv.
        coeff = [(-1) ** h * det(X, five[:h] + five[h + 1 :]) for h in range(5)]
        assert all(coeff[0] * v > 0 for v in coeff[:3]) and all(
            coeff[0] * v < 0 for v in coeff[3:]
        )
        for k in (i, j):
            cells.remove(T[k] | {P})
        patch = {frozenset((u, c, d, P)), frozenset((u, c, d, v)), frozenset((v, c, d, P))}
        assert not patch & cells
        cells |= patch
    assert len(cells) == len(old) + len(moves)
    if mesh:
        intersections(X, old, cells, count)
    for unused, word in zip(graph[f], words, strict=True):
        assert type(word) == int and 0 < word < 1 << (len(X) - 1) and not word & 1
        crossing = [[] for _ in graph]
        for (i, j), (a, b) in zip(edges, sides, strict=True):
            if ((word >> a) ^ (word >> b)) & 1:
                crossing[i].append(j)
                crossing[j].append(i)
        assert set(crossing[f]) == set(graph[f]) - {unused}
        assert all(len(row) in (0, 2) for row in crossing)
        seq = [f]
        prev, v = f, crossing[f][0]
        while v != f:
            assert v not in seq
            seq.append(v)
            u = only(set(crossing[v]) - {prev})
            prev, v = v, u
        assert set(seq) == {i for i, row in enumerate(crossing) if row}
        assert set(range(len(T))) - set(seq) <= set(touched)
        # Replace each single visit to an old support by its actual three cells.
        order = []
        idx = 1
        used = set()
        while idx < len(seq):
            t = seq[idx]
            if t not in touched:
                order.append(T[t] | {P})
                idx += 1
                continue
            e = touched[t]
            assert e not in used
            used.add(e)
            s = idx
            while idx < len(seq) and touched.get(seq[idx]) == e:
                idx += 1
            a = only(sides[e] & T[seq[s - 1]])
            b = only(sides[e] & T[seq[idx % len(seq)]])
            assert a != b
            i, j = edges[e]
            c, d = T[i] ^ T[j]
            order.extend(
                [frozenset((a, c, d, P)), frozenset((a, c, d, b)), frozenset((b, c, d, P))]
            )
        assert used == set(moves) and len(order) == len(cells) and set(order) == cells
        assert all(len(s & t) == 3 for s, t in pairwise(order))
        for cell, v in [(order[0], seq[1]), (order[-1], seq[-1])]:
            assert ((T[f] & T[v]) | {P}) < cell
        count["turn paths"] += 1


def verify(catalogue, mesh, listing):
    base = {}
    for line in catalogue.read_text().splitlines():
        r, n, *flat = map(int, line.split())
        assert len(flat) == 3 * n and (r, n) not in base
        base[r, n] = [flat[i : i + 3] for i in range(0, 3 * n, 3)]
    data = json.loads(Path(__file__).with_name("transitions.json").read_text())
    count = Counter()
    seen = set()
    empty = Path(__file__).with_name("empty.txt").read_text().splitlines()
    for line in empty:
        r, n, e, k, f = map(int, line.split())
        assert (r, n, e) not in seen and k == 3
        seen.add((r, n, e))
        graph = expand(base[r, n], e, k, f)
        T, edges, sides = sphere(graph)
        holes = census(graph, f, count)
        assert all(holes.values())
        assert all(f in pair or any(row.isdisjoint(pair) for row in holes.values())
                   for pair in edges)
    assert len(seen) == 30
    print("No candidate on any of the 30 designated openings", dict(count), flush=True)
    count.clear()
    for entry in data:
        r, n, e, k, f = entry["key"]
        assert (r, n, e) not in seen and k == 3
        seen.add((r, n, e))
        graph = expand(base[r, n], e, k, f)
        T, edges, sides = sphere(graph)
        holes = census(graph, f, count)
        C = {
            q
            for q, (i, j) in enumerate(edges)
            if f not in (i, j) and all({i, j} & row for row in holes.values())
        }
        assert sorted(sorted(sides[q]) for q in C) == entry["candidates"]
        count["candidates"] += len(C)
        points, free, extra = geometry(entry, T, edges, sides, f, C, count)
        m1, m2, *words = entry["two"]
        for t in (-1, 0, 1):
            paths(graph, T, edges, sides, f, points[t], free[t], [m1, m2], words, count, mesh)
        paths(graph, T, edges, sides, f, points[1], free[1], [extra], entry["one"], count, mesh)
        if listing:
            print(
                *entry["key"],
                len(C),
                entry["aligned"],
                entry["free"],
                sorted(sides[m1]),
                sorted(sides[m2]),
                flush=True,
            )
    assert len(seen) == 42 and count["candidates"] == 76 and count["turn paths"] == 144
    print("Twelve geometric transitions", dict(count))


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("catalogue", type=Path)
    parser.add_argument("--mesh", action="store_true")
    parser.add_argument("--list", action="store_true")
    opts = parser.parse_args()
    verify(opts.catalogue, opts.mesh, opts.list)
