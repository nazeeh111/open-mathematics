"""Exact face-dual routing over a bipyramid with disjoint two-facet attachments."""

import collections
from functools import cache
from itertools import pairwise


def pattern(m):
    edges = (
        [(i, (i + 1) % m) for i in range(m)]
        + [(m + i, m + (i + 1) % m) for i in range(m)]
        + [(i, m + i) for i in range(m)]
    )

    def run(start, used, ms):
        yield ms
        for j in range(start, len(edges)):
            a, b = edges[j]
            if (1 << a | 1 << b) & used:
                continue
            yield from run(j + 1, used | 1 << a | 1 << b, ms + (j,))

    return edges, run(0, 0, ())


def syms(m, E):
    idx = {frozenset(p): i for i, p in enumerate(E)}

    def pm(r, s, l, i):
        return ((i // m + l) % 2) * m + (r + s * (i % m)) % m

    return [
        tuple(idx[frozenset((pm(r, s, l, p), pm(r, s, l, q)))] for p, q in E)
        for r in range(m)
        for s in (-1, 1)
        for l in (0, 1)
    ]


@cache
def triang(poly):
    if len(poly) < 3:
        return ((),)
    return tuple(
        (*a, *b, (poly[0], poly[i], poly[-1]))
        for i in range(1, len(poly) - 1)
        for a in triang(poly[: i + 1])
        for b in triang(poly[i:])
    )


def configurations(m, full=False):
    out = []
    a, b = m, m + 1
    sides = [frozenset((i, (i + 1) % m)) for i in range(m)]

    def add(name, cells):
        adj = [
            sum(1 << j for j, d in enumerate(cells) if len(c & d) == 3) for c in cells
        ]
        owners = [
            next(j for j, t in enumerate(cells) if s | {pole} <= t)
            for pole in (a, b)
            for s in sides
        ]
        out.append((name, adj, owners, tuple(cells)))

    add("axial", [s | {a, b} for s in sides])
    fans = {
        tuple(
            sorted(
                tuple(sorted((i, (i + j) % m, (i + j + 1) % m)))
                for j in range(1, m - 1)
            )
        )
        for i in range(m)
    }
    for T in triang(tuple(range(m))) if full else sorted(fans):
        tri = list(map(frozenset, T))
        degrees = [sum(len(t & s) == 2 for s in tri) for t in tri]
        name = (
            "fan"
            if set.intersection(*map(set, tri))
            else "strip"
            if max(degrees) <= 2
            else "branch"
        )
        add(name, [t | {p} for p in (a, b) for t in tri])
    return sorted(out, key=lambda d: ["axial", "fan", "strip", "branch"].index(d[0]))


def hp(adj):
    n = len(adj)
    full = (1 << n) - 1

    @cache
    def go(v, U):
        if not U:
            return (v,)
        open = U | 1 << v
        w = U
        leaves = 0
        while w:
            x = w & -w
            w -= x
            k = (adj[x.bit_length() - 1] & open).bit_count()
            if not k:
                return False
            if k == 1:
                leaves += 1
                if leaves > 1:
                    return False
        opts = adj[v] & U
        while opts:
            bit = opts & -opts
            opts -= bit
            if tail := go(bit.bit_length() - 1, U - bit):
                return (v, *tail)
        return False

    for i in range(n):
        if order := go(i, full ^ (1 << i)):
            assert len(order) == len(set(order)) == n and all(
                adj[x] & (1 << y) for x, y in pairwise(order)
            )
            return order
    return None


def attach(A, O, E, marks):
    adj = A.copy()
    for e in marks:
        x, y = [O[i] for i in E[e]]
        j = len(adj)
        adj[x] |= 1 << j
        adj[y] |= 1 << (j + 1)
        adj.extend([1 << x | 1 << (j + 1), 1 << y | 1 << j])
    return adj


def sweep(m):
    # Reflection and rotation permute side labels, and swapping the poles
    # exchanges layers. They act on the combinatorial templates regardless
    # of which Euclidean realization supplies the labelled bipyramid.
    edges, matchings = pattern(m)
    perms = syms(m, edges)
    cones = configurations(m)
    others = None
    seen = set()
    counts = collections.Counter()
    reps = collections.Counter()
    first = None
    for marks in matchings:
        if marks in seen:
            continue
        orbit = {tuple(sorted(p[j] for j in marks)) for p in perms}
        assert not seen & orbit
        seen.update(orbit)
        for name, adj, owners, cells in cones:
            if hp(attach(adj, owners, edges, marks)):
                break
        else:
            if others is None:
                others = [
                    t
                    for t in configurations(m, True)
                    if t[0] != "fan" and t[0] != "axial"
                ]
            for name, adj, owners, cells in others:
                if order := hp(attach(adj, owners, edges, marks)):
                    if first is None:
                        first = (marks, cells, order)
                    break
            else:
                name = "none"
        counts[name] += len(orbit)
        reps[name] += 1
    return len(seen), counts, reps, first


def certificate(m, example):
    marks, central, order = example
    ports, _ = pattern(m)
    ring = [frozenset((p, i, (i + 1) % m)) for p in (m, m + 1) for i in range(m)]
    mesh = list(central)
    for tip, mark in enumerate(marks, m + 2):
        mesh.extend(ring[k] | {tip} for k in ports[mark])
    path = [mesh[i] for i in order]
    assert len(set(path)) == len(mesh) and set(path) == set(mesh)
    assert all(len(x & y) == 3 for x, y in pairwise(path))
    return {
        "rim_size": m,
        "poles": [m, m + 1],
        "matching": [ports[i] for i in marks],
        "traversal": [sorted(t) for t in path],
    }


def nonagon():
    m = 9
    marks = (0, 3, 6, 9, 12, 15, 20, 23, 26)
    edges, _ = pattern(m)
    counts = collections.Counter()
    first = None
    for name, adj, owners, cells in configurations(m, full=True):
        order = hp(attach(adj, owners, edges, marks))
        counts[name, bool(order)] += 1
        if name == "strip" and order and first is None:
            first = certificate(m, (marks, cells, order))
    assert counts == {
        ("axial", False): 1,
        ("fan", False): 9,
        ("strip", False): 75,
        ("strip", True): 60,
        ("branch", False): 203,
        ("branch", True): 82,
    }
    print(
        "Nonagon exception: 0/9 rim fans, 60/135 other strips, 82/285 branched triangulations."
    )
    return first


if __name__ == "__main__":
    import argparse
    import json
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "sizes", nargs="*", type=int, help="rim orders (default 3 through 9)"
    )
    parser.add_argument(
        "--witness",
        type=Path,
        help="write the first non-fan witness from the selected orders",
    )
    parser.add_argument(
        "--exception",
        action="store_true",
        help="test every nonagon triangulation on the exceptional matching",
    )
    args = parser.parse_args()
    expected = {
        3: (31, 1, 0),
        4: (97, 11, 0),
        5: (271, 71, 0),
        6: (751, 353, 0),
        7: (2031, 1513, 0),
        8: (5443, 5953, 0),
        9: (14431, 22192, 3),
        10: (37967, 79730, 35),
    }
    exported = False
    if args.exception:
        special = nonagon()
        if args.witness:
            args.witness.write_text(json.dumps(special) + "\n")
            exported = True
    for m in args.sizes or range(3, 10):
        assert m >= 3
        total, counts, reps, example = sweep(m)
        if m in expected:
            assert tuple(counts[k] for k in ("axial", "fan", "strip")) == expected[m]
            assert total == sum(expected[m])
        print(
            f"m={m}: {total} labelled matchings, stages {dict(counts)}, symmetry types {dict(reps)}"
        )
        if example and args.witness and not exported:
            args.witness.write_text(json.dumps(certificate(m, example)) + "\n")
            exported = True
