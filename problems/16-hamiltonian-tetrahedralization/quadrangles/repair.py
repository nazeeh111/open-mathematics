#!/usr/bin/env python3
"""Replay the remaining openings using only rotation words and color masks.

No assumptions about completeness of a coloring search. We inspect the
dual on color changes directly and branch over all possible obstructions.
"""
import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
import sys


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def polygon_edges(f):
    for u, v in zip(f, f[1:] + f[:1]):
        yield (u, v) if u < v else (v, u)


def data(word, j, k):
    rings = [tuple(ord(a) - ord('a') for a in row) for row in word.split(',')]
    ordinary = {v for v, row in enumerate(rings) if len(row) > 4}
    tri = [(v, a, b) for v, row in enumerate(rings) if v in ordinary
           for a, b in zip(row, row[1:] + row[:1])
           if v < min(a, b) and {a, b} <= ordinary]
    holes = [row for row in rings if len(row) == 4]
    faces = tri + holes
    require(len(tri) + 4 * len(holes) == 2 * len(rings) - 4, "face counts")
    require(0 <= j < len(faces), "opening index")
    rim = faces[j]
    require(0 <= k < (3 if len(rim) == 3 else 8), "request index")
    boundary = list(polygon_edges(rim))
    if len(rim) == 3:
        contacts = {boundary[k], boundary[k - 1]}
    elif k in (2, 7):
        contacts = set(boundary)
        # Test connectivity after splitting the opening into two faces.
        # k=2 requests the visits around corners 1,3 outside the opening.
        a, b, c, d = rim
        faces = faces.copy()
        if k == 2:
            faces[j] = (a, b, d)
            faces.append((b, c, d))
        else:
            faces[j] = (a, b, c)
            faces.append((a, c, d))
    else:
        sides = {0: (3, 0), 1: (1, 3), 3: (2, 3), 4: (0, 2), 5: (1, 2), 6: (0, 1)}
        contacts = {boundary[i] for i in sides[k]}
    edges = defaultdict(list)
    for i, face in enumerate(faces):
        require(set(face) <= ordinary, "a center on a face")
        for e in polygon_edges(face):
            edges[e].append(i)
    require(all(len(x) == 2 for x in edges.values()), "incidence count")
    # Each potential strict flip or diagonal exchange uses two ordinary
    # triangles. The opposed face cannot be the opened face.
    usable = [set() for _ in tri]
    for e, (a, b) in edges.items():
        if j not in (a, b) and max(a, b) < len(tri):
            usable[a].add(e)
            usable[b].add(e)
    return ordinary, tri, faces, rim, boundary, contacts, edges, usable


def witness(instance, j, red):
    sites, tri, faces, _, boundary, contacts, edges, usable = instance
    require(red > 0 and not (red & ~sum(1 << x for x in sites)), "color mask")

    def mixed(e):
        return (red >> e[0] ^ red >> e[1]) & 1

    require({e for e in boundary if mixed(e)} == contacts, "wrong contacts")
    adj = [[] for _ in faces]
    for e, (a, b) in edges.items():
        if mixed(e):
            adj[a].append(b)
            adj[b].append(a)
    missed = frozenset(i for i, row in enumerate(adj) if not row)
    require(j not in missed and all(i < len(tri) for i in missed), "missing hole")
    require(all(len(row) in (0, 2, 4) for row in adj), "odd degree")
    require(all(not missed.issuperset(pair) for pair in edges.values()), "touching omissions")
    seen, todo = {j}, [j]
    while todo:
        for u in adj[todo.pop()]:
            if u not in seen:
                todo.append(u)
                seen.add(u)
    require(len(seen) + len(missed) == len(faces), "disconnected support")
    # By construction a used triangle next to a missed triangle uses
    # both other sides. It cannot be needed by a second omission.
    return missed


def chargeable(edges, eligible, pairs):
    """Can every edge be charged to one of its endpoints?"""
    if len(edges) > 2 * len(eligible):
        return False
    paid = defaultdict(list)

    def can(a, b):
        if a not in eligible or len(paid[a]) == 2:
            return False
        if not paid[a]:
            return True
        return frozenset((a, b, paid[a][0])) in pairs

    def rec(todo):
        if not todo:
            return True
        # A forced charge can be tried first. Otherwise exhaust both ends.
        for a, b in todo:
            choices = [(x, y) for x, y in ((a, b), (b, a)) if can(x, y)]
            if len(choices) <= 1:
                break
        for u, v in choices:
            paid[u].append(v)
            ok = rec(todo - {(a, b)})
            paid[u].pop()
            if ok:
                return True
        return False

    return rec(edges)


def verify(word, j, k, masks):
    instance = data(word, j, k)
    sites, tri, _, rim, _, _, _, usable = instance
    candidates = {}
    for mask in masks:
        missed = witness(instance, j, mask)
        if all(usable[i] for i in missed):
            candidates[missed] = mask
    # The next argument works for arbitrary nonadjacent omission sets.
    singles = frozenset(next(iter(m)) for m in candidates if len(m) == 1)
    larger = sorted((m for m in candidates if len(m) != 1 and not m & singles),
                    key=lambda m: (len(m), -sum(len(usable[i]) for i in m), sorted(m)))
    pairs = {frozenset(f) for i, f in enumerate(tri) if i != j}
    selected = {candidates[frozenset([i])] for i in singles}
    for extra in (rim if len(rim) == 4 else [None]):
        eligible = sites.difference(rim)
        if extra is not None:
            eligible.add(extra)

        @lru_cache(maxsize=None)
        def ruled_out(blocked):
            edges = set().union(*(usable[i] for i in blocked))
            if not chargeable(edges, eligible, pairs):
                return True
            # Any simultaneous failure must also block at least one
            # omission of the next still viable witness.
            for m in larger:
                if not m & blocked:
                    selected.add(candidates[m])
                    return all(ruled_out(blocked | {i}) for i in m)
            return False

        if not ruled_out(singles):
            return None
    return sorted(selected)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="write a sufficient sublist")
    args = parser.parse_args()
    count = multi = lost = 0
    for line in sys.stdin:
        word, j, k, *colors = line.split()
        j, k = int(j), int(k)
        selected = verify(word, j, k, map(int, colors))
        count += 1
        if selected is None:
            print("unverified", word, j, k, file=sys.stderr)
            lost += 1
            continue
        instance = data(word, j, k)
        if any(len(witness(instance, j, red)) > 1 for red in selected):
            multi += 1
        if args.emit:
            print(word, j, k, *selected)
    print("requests", count, "multiple", multi, "unverified", lost, file=sys.stderr)
    if lost:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
