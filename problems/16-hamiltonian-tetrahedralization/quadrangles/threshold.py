#!/usr/bin/env python3
"""Check the sharp rank threshold of the two local charging rules.

This small calculation is independent of the census and its data files.
"""
from collections import defaultdict
from itertools import combinations, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

WORD = ("bcdefg,aghijklc,abld,aclmnope,adpqf,aeqrg,afrhb,bgrsi,bhspotj,bituk,"
        "bjuml,bkmdc,dlkun,dmuto,dntip,doisqe,epsrf,fqshg,hrqpi,ionuj,jtnmk")
BLOCK = (14, 15, 17, 18, 20, 21, 25, 26, 28, 29, 31, 32, 33)
PAYMENTS = ((15, 16), (4, 16), (5, 17), (6, 17), (7, 18), (19, 20),
            (9, 20), (10, 12), (10, 20), (12, 20), (13, 19), (8, 18),
            (15, 18), (5, 16), (7, 17), (13, 20))
FIVE = {15: 2002955, 17: 1675403, 18: 1871915, 20: 1806347, 33: 1609899}


def connected(graph, vertices):
    first = min(vertices)
    seen = {first}
    todo = [first]
    while todo:
        for x in graph[todo.pop()]:
            if x in vertices and x not in seen:
                seen.add(x)
                todo.append(x)
    return seen == vertices


def sphere():
    rings = [tuple(ord(c) - 97 for c in row) for row in WORD.split(",")]
    sites = set(range(21))
    assert len(rings) == 21 and connected(rings, sites)
    assert [v for v in sites if len(rings[v]) == 4] == [2]
    assert rings[2] == (0, 1, 11, 3)
    faces = []
    for v, row in enumerate(rings):
        assert len(row) == len(set(row)) >= 4 and set(row) <= sites - {v}
        for a, b in zip(row, row[1:] + row[:1]):
            assert v in rings[a] and a in rings[b]
            # The same oriented face occurs at all three corners.
            assert rings[a][rings[a].index(v) - 1] == b
            if v < a and v < b:
                faces.append(frozenset((v, a, b)))
    # The rotation therefore gives an orientable closed surface
    # with 21 sites, 57 sides and 38 faces.
    assert sum(map(len, rings)) == 114 and len(faces) == len(set(faces)) == 38
    for triple in combinations(sites, 3):
        if all(x in rings[y] for x, y in combinations(triple, 2)):
            assert frozenset(triple) in faces
    for quad in combinations(sites, 4):
        if all(len(set(quad) & set(rings[x])) == 2 for x in quad):
            assert set(quad) == set(rings[2])
    return [f for f in faces if 2 not in f] + [frozenset(rings[2])]


def main():
    faces = sphere()
    assert len(faces) == 35
    rim = faces[-1]
    sites = set(range(21)) - {2}
    sides = defaultdict(list)
    for i, f in enumerate(faces[:-1]):
        for pair in combinations(f, 2):
            sides[frozenset(pair)].append(i)
    for edge in ((0, 1), (1, 11), (11, 3), (3, 0)):
        sides[frozenset(edge)].append(34)
    assert all(len(pair) == 2 for pair in sides.values())
    # Each pair paid by v must occur in a common ordinary triangle.
    paid = []
    for v, (x, y) in enumerate(PAYMENTS, 4):
        assert v not in rim or v == 11
        assert frozenset((v, x, y)) in faces[:-1]
        paid.extend((frozenset((v, x)), frozenset((v, y))))
    def edges(indices):
        return {e for e, adj in sides.items() if not e <= rim and set(adj).intersection(indices)}
    assert len(paid) == len(set(paid)) == 32 and set(paid) == edges(BLOCK)

    # The requested changes are on sides 1 and 2. Fixing 0 red
    # leaves 16 free choices. Test the mixed dual directly by adjacency.
    free = sorted(sites - set(rim))
    assert len(free) == 16
    distinct = set()
    found = set()
    total = singles = 0
    for bits in product((False, True), repeat=len(free)):
        red = {0, 1, 3} | {x for x, b in zip(free, bits) if b}
        blue = sites - red
        missed = frozenset(i for i, f in enumerate(faces) if f <= red or f <= blue)
        if len(missed) > 2 or any(len(faces[i] & faces[j]) == 2
                                 for i, j in combinations(missed, 2)):
            continue
        graph = defaultdict(list)
        for edge, (x, y) in sides.items():
            if red & edge and blue & edge:
                graph[x].append(y)
                graph[y].append(x)
        if not connected(graph, set(range(35)) - missed):
            continue
        total += 1
        singles += int(len(missed) == 1)
        distinct.add(missed)
        assert not missed.isdisjoint(BLOCK)
        if len(missed) == 1:
            f, = missed
            if sum(1 << x for x in red) == FIVE[f]:
                found.add(f)
    assert found == set(FIVE)
    assert total == 146 and (singles, total - singles) == (28, 118)
    assert len(distinct) == 54
    active = edges(FIVE)
    assert (len(active), len(set().union(*active))) == (14, 8)
    print("normalized colorings", 2**len(free), "witnesses", total)
    print("omission sets", len(distinct), "all hit by a chargeable set")
    print("five singleton witnesses require 14 charges on eight sites")


if __name__ == "__main__":
    main()
