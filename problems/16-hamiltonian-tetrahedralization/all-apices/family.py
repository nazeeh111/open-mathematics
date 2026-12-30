"""Construct the whole example and verify the path and loss certificates.

The homogeneous coordinates are evaluated exactly at a positive rational
parameter chosen by a uniform determinant coefficient bound. The optional
geometric check verifies leading signs before the high-order perturbation.
"""
import argparse
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path

import check as cap
import template as z

if not __debug__:
    raise RuntimeError("Run without -O.")

PASS = [0, 5, 1, 3, 2, 4, 7, 9, 8, 10, 6, 11]
SPLIT = [[0, 4, 2, 3, 6, 10, 8, 5, 1], [9, 7, 11]]
SINGLE = [0, 4, 2, 3, 1, 5]


def belt(j):
    a, b, c = 3*j, 3*j+1, 3*j+2
    x, y, w = a+3, b+3, c+3
    return [z.simplex(*f) for f in
            [(b, c, x), (c, a, y), (a, b, w), (a, y, w), (b, w, x), (c, x, y)]]


def host(h, broken):
    assert h >= 1 and broken <= set(range(h-1))
    top = (0, 1, 2)
    bottom = tuple(i+9*h for i in top)
    paths = [[top]]
    slots = [top]
    j = 0

    def add(indices, fs):
        paths[-1].extend(fs[i] for i in indices)

    def spacer():
        nonlocal j
        add([2, 4, 0, 5, 1, 3], belt(j))
        j += 1

    spacer()
    for i in range(h-1):
        fs = belt(j)+belt(j+1)
        slots.extend((fs[1], fs[9]))
        if i in broken:
            add(SPLIT[0], fs)
            paths.append([])
            add(SPLIT[1], fs)
        else:
            add(PASS, fs)
        j += 2
        spacer()
    fs = belt(j)
    slots.append(fs[1])
    add(SINGLE, fs)
    j += 1
    spacer()
    assert j == 3*h
    slots.append(bottom)
    paths[-1].append(bottom)
    assert len(slots) == 2*h+1
    assert len(set().union(*map(set, slots))) == len(slots)*3
    flat = [f for row in paths for f in row]
    assert set(flat) == {top, bottom} | {f for i in range(j) for f in belt(i)}
    assert len(flat) == len(set(flat)) == 18*h+2
    for row in paths:
        assert row[0] in slots and row[-1] in slots and len(row) > 1
        assert all(len(z.common(a, b)) == 2 for a, b in zip(row, row[1:]))
    return paths, slots


def sphere(d, h, slots):
    size = 9*h+3
    maps = {}
    faces = {f for i in range(3*h) for f in belt(i)} - set(slots)
    for slot in slots:
        labels = slot + tuple(range(size, size+121))
        size += 121
        maps[slot] = labels
        faces.update(z.simplex(*(labels[i] for i in f)) for f in d.faces)
    assert size == 251*h+124 and len(faces) == 2*size-4
    edges = z.incidence(faces)
    assert all(len(ff) == 2 for ff in edges.values())
    degree = Counter(x for e in edges for x in e)
    assert set(degree) == set(range(size))
    assert min(degree.values()) == 4 and max(degree.values()) == 33
    return maps, faces


def spacers(h):
    return set(range(0, 3*h-2, 3)) | {3*h-1}


def quadrangles(h):
    result = {}
    for j in spacers(h):
        fs = belt(j)
        for i in range(3):
            a, b = fs[i], fs[3+(i+2) % 3]
            corners = set(a) | set(b)
            assert len(corners) == 4
            result[a] = result[b] = corners
    return result


def realization(d, h, maps, flat):
    denominator = 64**(3*h)
    coefficients = []
    ring = [(denominator, 0), (0, denominator), (-denominator, -denominator)]
    for j in range(3*h+1):
        height = denominator - denominator // 64**j
        for u, v in ring:
            coefficients.append(((u, v, height, denominator), (0, 0, 0, 0)))
        if flat and j in spacers(h):
            ring = ring[1:]+ring[:1]
            ring = [(u//4, v//4) for u, v in ring]
        else:
            ring = [(-u//4, -v//4) for u, v in ring]
    center = (0, 0, denominator//2)
    for slot, labels in maps.items():
        a, b, c = [coefficients[i][0] for i in slot]
        for j, v in enumerate(labels[3:], 3):
            assert v == len(coefficients)
            X, Y, D = d.pos[j]
            zero = tuple((D-X-Y)*a[i]+X*b[i]+Y*c[i] for i in range(4))
            linear = tuple(d.heights[j]*(a[i]-center[i]) for i in range(3)) + (0,)
            coefficients.append((zero, linear))
    rows = []
    M = 1
    for i, (zero, linear) in enumerate(coefficients):
        high = tuple(zero[3]*i**k for k in (1, 2, 3)) + (0,)
        if flat:
            high = (0, 0, 0, 0)
        M = max(M, *(abs(v) for r in (zero, linear, high) for v in r))
        rows.append((zero, linear, high))
    L = 1 + 24*(3*M)**4
    result = []
    for zero, linear, high in rows:
        exact = tuple(x*L**4 + y*L**3 + w for x, y, w in zip(zero, linear, high))
        g = gcd(*exact)
        assert g and exact[3] > 0
        result.append(tuple(v//g for v in exact))
    print("Coordinates", len(rows), "rows, denominator parameter bits", L.bit_length(),
          "max reduced entry bits", max(v.bit_length() for q in result for v in q))
    return rows, result


def plane(a, b, c):
    return tuple((-1)**(1+j)*z.det(*(r[:j]+r[j+1:] for r in (a, b, c)))
                 for j in range(4))


def linear_plane(rows, face):
    a, b, c = [rows[i] for i in face]
    constant = plane(a[0], b[0], c[0])
    linear = tuple(sum(entries) for entries in zip(plane(a[1], b[0], c[0]),
                  plane(a[0], b[1], c[0]), plane(a[0], b[0], c[1])))
    return constant, linear


def leading(normals, row):
    (a, b), (x, y, _) = normals, row
    return z.dot(a, x) or (z.dot(b, x) + z.dot(a, y))


def verify_geometry(d, maps, faces, rows, h, flat):
    # Every prescribed facet stays strictly supporting after perturbation.
    count = 0
    flatfaces = quadrangles(h) if flat else {}
    if flat:
        assert set(flatfaces) <= faces
        actual = set(z.incidence(faces))
        for f, q in flatfaces.items():
            diagonal, = [e for e in z.subfaces(f) if any(g != f and f2 == q and
                         set(e) <= set(g) for g, f2 in flatfaces.items())]
            actual.discard(diagonal)
        degrees = Counter(v for edge in actual for v in edge)
        assert min(degrees.values()) == 4 and max(degrees.values()) == 33
        print("Quadrilateral facets", len(flatfaces)//2)
    for face in sorted(faces):
        planes = linear_plane(rows, face)
        sign = None
        for j, row in enumerate(rows):
            if j in face:
                continue
            value = leading(planes, row)
            if j in flatfaces.get(face, ()):
                assert not value and not any(row[1]) and not any(row[2])
                assert all(not any(rows[i][1]) and not any(rows[i][2]) for i in face)
                continue
            assert value
            if sign is None:
                sign = value > 0
            assert (value > 0) == sign
            count += 1
    print("Strict facet tests", count)
    checked = 0
    for labels in maps.values():
        outside = set(range(len(rows))) - set(labels)
        # Projection tests on every charged side and every free old edge.
        sides = d.charged | {d.core.translate(e) for e in z.incidence(d.core.template.t)}
        edges = z.incidence(d.faces)
        for e in sides:
            u, v = [z.other(f, e) for f in edges[e]]
            a, b = [plane(*(rows[labels[i]][0] for i in (u, v, x))) for x in e]
            for p in outside:
                x, y = z.dot(a, rows[p][0]), z.dot(b, rows[p][0])
                assert x and y and ((x > 0) == (y > 0)) == (e in d.walls)
                checked += 1
    print("Remote apex and side tests", checked)


def order_key(row, i):
    def port(other):
        side = z.common(row[i], other)
        return cap.CONTACTS.index(tuple(row[i].index(s) for s in side))
    return port(row[i-1]) if i else None, port(row[i+1]) if i+1 < len(row) else None


def route(d, maps, paths, chosen, repaired):
    p = maps[chosen][d.apex]
    result = []
    for row in paths:
        path = []
        for i, f in enumerate(row):
            if f not in maps:
                path.append(z.simplex(p, *f))
                continue
            ports = order_key(row, i)
            role = "own" if f == chosen else ("end" if None in ports else "far")
            local = cap.cap_order(d, role, ports, repaired)
            path.extend(z.simplex(*(p if j == -1 else maps[f][j] for j in t)) for t in local)
        result.append(path)
    return result


def host_cycle(h, slots):
    # Replace J in each successive belt. The two orders alternate because
    # the contacts at J are 3,5 and 3,4, respectively.
    left, right = [(0, 1, 2)], []
    for j in range(3*h):
        faces = belt(j)
        front, back = ([0, 4, 2, 3], [5, 1]) if not j % 2 else ([0, 5, 1, 3], [4, 2])
        left.extend(faces[i] for i in front)
        right.extend(faces[i] for i in reversed(back))
    row = left + [tuple(range(9*h, 9*h+3))] + right[::-1]
    assert len(set(row)) == len(row) == 18*h+2 and set(slots) <= set(row)
    assert all(len(z.common(a, b)) == 2 for a, b in z.cycle_edges(row))
    # Start after an edge whose endpoints are both ordinary triangles.
    j = next(i for i, f in enumerate(row) if f not in slots and row[i-1] not in slots)
    return row[j:] + row[:j]


def materialize(d, maps, faces, paths, chosen, cyclic=False):
    p = maps[chosen][d.apex]
    endpoint = {f for seq in paths for f in (seq[0], seq[-1])}
    assert chosen not in endpoint
    initial = {z.simplex(p, *f) for f in faces if p not in f}
    if cyclic:
        assert len(paths) == 1 and endpoint.isdisjoint(maps)
    allowed = 0 if cyclic else len(paths)
    D = len(maps)-1-2*allowed
    assert D >= 0
    flips = [[], []]
    final = set(initial)
    blocked = set()
    for f, labels in maps.items():
        if f in endpoint:
            continue
        role = "own" if f == chosen else "far"
        for j, (wall, tips) in enumerate(cap.changes(d, role)):
            x = z.simplex(*(p if i == -1 else labels[i] for i in wall))
            y = z.simplex(*(labels[i] for i in tips))
            flips[j].append((x, y))
            if j == 1:
                blocked.add(x)
    for layer in flips:
        removed = set()
        for x, y in layer:
            old = {z.simplex(*x, v) for v in y}
            new = {z.simplex(*u, *y) for u in z.subfaces(x)}
            assert old <= final and not (old & removed) and not (new & final)
            removed.update(old)
            final.difference_update(old)
            final.update(new)
    assert len(blocked) == D
    assert len(initial-final) == 3*D+2
    assert len(final)-len(initial) == 2*D+1 == sum(p not in t for t in final)
    old = z.incidence(initial)
    new = z.incidence(final)
    assert all(len(ts) in (1, 2) for ts in new.values())
    assert {f for f, ts in new.items() if len(ts) == 1} == faces
    assert set(old)-set(new) == {wall for layer in flips for wall, _ in layer}
    assert len(set(old)-set(new)) == 2*D+1
    for repaired in (False, True):
        result = route(d, maps, paths, chosen, repaired)
        flat = [t for seq in result for t in seq]
        assert len(flat) == len(set(flat))
        if repaired:
            assert set(flat) == final
        else:
            assert set(flat) <= initial and len(initial-set(flat)) == D+1
        for seq in result:
            if cyclic:
                assert len(z.common(seq[-1], seq[0])) == 3
            assert all(len(z.common(a, b)) == 3 for a, b in zip(seq, seq[1:]))
    return p, flips, result


def run(h, geometric, save, flat):
    assert h >= 1
    d = cap.make()
    _, slots = host(h, set())
    maps, faces = sphere(d, h, slots)
    rows, points = realization(d, h, maps, flat)
    if geometric:
        verify_geometry(d, maps, faces, rows, h, flat)
    cycle = host_cycle(h, slots)
    for slot in slots:
        materialize(d, maps, faces, [cycle], slot, cyclic=True)
    print("Cycles checked", len(slots), "choices of apex")
    for r in range(1, h+1):
        count = 0
        sample = None
        for cuts in combinations(range(h-1), r-1):
            paths, again = host(h, set(cuts))
            assert slots == again and len(paths) == r
            endpoint = {f for row in paths for f in (row[0], row[-1])}
            for f in slots:
                if f not in endpoint:
                    sample = materialize(d, maps, faces, paths, f)
                    count += 1
        print("Path count", r, "checked", count, "choices of cuts and apex")
        if r == 1 and save:
            p, flips, result = sample
            with save.open("x") as out:
                print("apex", p, file=out)
                for j, q in enumerate(points):
                    print("vertex", j, *(hex(x) for x in q), file=out)
                for f in sorted(faces):
                    print("facet", *f, file=out)
                for j, layer in enumerate(flips):
                    for wall, tips in layer:
                        print("flip", j+1, *wall, *tips, file=out)
                for t in result[0]:
                    print("cell", *t, file=out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, nargs="?", default=2)
    parser.add_argument("--geometry", action="store_true")
    parser.add_argument("--export", type=Path)
    parser.add_argument("--flat", action="store_true", help="Use the quadrilateral spacers.")
    args = parser.parse_args()
    run(args.h, args.geometry, args.export, args.flat)
