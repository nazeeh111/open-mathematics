"""Independent exact check of a rational tetrahedralization and its chosen faces."""

import argparse
import json
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path


def vec(a, b):
    return tuple(x - y for x, y in zip(a, b))


def normal(a, b):
    return tuple(
        a[(i + 1) % 3] * b[(i + 2) % 3] - a[(i + 2) % 3] * b[(i + 1) % 3] for i in range(3)
    )


def value(n, x):
    return sum(u * v for u, v in zip(n, x))


def compatible(A, B, P):
    """Separate disjoint cells, or strictly separate both sets of noncommon vertices."""
    common = set(A) & set(B)
    need = set(A + B) - common

    def directions():
        for T in (A, B):
            for a, b, c in combinations(T, 3):
                yield normal(vec(P[a], P[b]), vec(P[a], P[c]))
        for a, b in combinations(A, 2):
            for c, d in combinations(B, 2):
                yield normal(vec(P[a], P[b]), vec(P[c], P[d]))

    for n in directions():
        h = {a: value(n, P[a]) for a in A + B}
        X, Y = [h[i] for i in A], [h[i] for i in B]
        if max(X) < min(Y) or min(X) > max(Y):
            return not common
        if common and (max(X) == min(Y) or min(X) == max(Y)):
            z = h[next(iter(common))]
            need = {i for i in need if h[i] == z}
            if not need:
                return True
    return False


def check(data, result, pairs=True):
    if not __debug__:
        raise RuntimeError("replay requires assertions")
    points = data["vertices"]
    assert all(len(v) == 3 and all(type(x) in (int, str) for x in v) for v in points)
    P = [tuple(map(Fraction, v)) for v in points]
    scale = lcm(*(x.denominator for v in P for x in v))
    P = [tuple(int(scale * x) for x in v) for v in P]
    n = len(P)
    V = set(range(n))
    assert len(set(P)) == n

    def labels(rows, k):
        out = set()
        for row in rows:
            assert all(type(x) is int for x in row) and len(row) == len(set(row)) == k
            assert set(row) <= V
            out.add(tuple(sorted(row)))
        assert len(out) == len(rows)
        return out

    marks = labels(data.get("marks", []), 3)
    cells = sorted(labels(result["cells"], 4))
    selected = labels(result["selected"], 3)
    assert set().union(*cells) == V

    def sides(f):
        a, b, c = (P[i] for i in f)
        u = normal(vec(b, a), vec(c, a))
        assert u != (0, 0, 0)
        A, B, C = u
        x, y, z = a
        k = A * x + B * y + C * z
        return [A * i + B * j + C * l - k for i, j, l in P]

    def det(a, b, c, d):
        return value(normal(vec(P[b], P[a]), vec(P[c], P[a])), vec(P[d], P[a]))

    # Reconstruct supporting planes independently, without assuming triangular facets.
    facets = set()
    for f in combinations(range(n), 3):
        h = sides(f)
        if min(h) == 0 or max(h) == 0:
            facets.add(frozenset(i for i in V if not h[i]))
    assert all(frozenset.intersection(*(F for F in facets if i in F)) == {i} for i in V)
    assert all(frozenset(f) in facets for f in marks)
    hull_edges = {F & G for F, G in combinations(facets, 2) if len(F & G) == 2}
    inc = defaultdict(list)
    for i, c in enumerate(cells):
        assert det(*c)
        for f in combinations(c, 3):
            inc[f].append(i)
    assert selected <= inc.keys()
    outside = defaultdict(list)
    graph = defaultdict(list)
    for f, owners in inc.items():
        h = sides(f)
        if min(h) < 0 < max(h):
            a, b = owners
            (i,) = set(cells[a]) - set(f)
            (j,) = set(cells[b]) - set(f)
            assert h[i] * h[j] < 0
            if f in selected:
                graph[a].append(b)
                graph[b].append(a)
        else:
            assert len(owners) == 1 and (f in marks) == (f in selected)
            outside[frozenset(i for i in V if not h[i])].append(f)
    assert marks <= selected and set(outside) == facets
    for F, tri in outside.items():
        D = Counter(frozenset(e) for t in tri for e in combinations(t, 2))
        assert len(tri) == len(F) - 2 and set(D.values()) <= {1, 2}
        assert {e for e in D if D[e] == 1} == {e for e in hull_edges if e <= F}
    # Nonzero cells, opposite owners, complete supporting boundary and volume.
    vol = sum(abs(det(*t)) for t in cells)
    assert vol == sum(abs(det(0, *t)) for L in outside.values() for t in L)
    if pairs:
        for a, b in combinations(cells, 2):
            assert compatible(a, b, P), (a, b)
    has_diagonal = any(not any(set(e) <= F for F in facets) for e in combinations(V, 2))
    degrees = [len(selected.intersection(combinations(t, 3))) for t in cells]
    if has_diagonal:
        assert set(degrees) == {2}
        if n >= 6:
            assert len(cells) <= 4 * n - 17
    else:
        assert not marks and max(degrees) <= 2 and sum(degrees) == 2 * len(cells) - 2
    # Unroll all selected components, checking any reported connected order in full.
    seen = set()
    paths, cycles = [], []
    for t in sorted(range(len(cells)), key=lambda i: len(graph[i])):
        if t in seen:
            continue
        row = []
        x = t
        while x is not None:
            assert x not in seen
            seen.add(x)
            row.append(x)
            x = next((z for z in graph[x] if z not in seen), None)
        if len(graph[t]) == 2:
            assert len(row) >= 3 and t in graph[row[-1]]
            cycles.append(row)
        else:
            assert len(graph[row[-1]]) <= 1
            paths.append(row)
    if has_diagonal:
        assert len(paths) * 2 == len(marks)
    else:
        assert len(paths) == 1 and not cycles
    return {
        "n": n,
        "cells": len(cells),
        "volume6": str(Fraction(vol, scale**3)),
        "paths": list(map(len, paths)),
        "cycles": list(map(len, cycles)),
        "order": [cells[i] for i in (paths + cycles)[0]] if len(paths + cycles) == 1 else None,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("points", type=Path)
    parser.add_argument("certificate", type=Path)
    a = parser.parse_args()
    print(
        json.dumps(
            check(json.loads(a.points.read_text()), json.loads(a.certificate.read_text()))
        )
    )


if __name__ == "__main__":
    main()
