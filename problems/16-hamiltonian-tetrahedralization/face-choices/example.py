"""A 35-vertex hull with six orders, using exact integer arithmetic."""
import argparse
from collections import defaultdict
from functools import cache
from itertools import combinations, product

from verify import (TARGET, TRIPLES, cell, cyclic, feasible, fillings, find_paths,
                    geometry_graph, pairings, read_table, signed_index, unsafe)

POLE = 34
RING = ((3, 0), (2, 2), (-2, 2), (-3, 0), (-2, -2), (2, -2))
POINTS = [(r*x, r*y, 80*(j-2)) for j, r in enumerate((80, 88, 90, 86, 78))
          for x, y in RING]
POINTS += [(1, 80, -180), (-2, -80, -180), (3, 78, 180), (-1, -78, 180),
           (225, 92, -31)]
DOUBLE = [tuple(range(6)) + (30, 31, POLE),
          tuple(range(24, 30)) + (32, 33, POLE)]
PANELS = [(6*j+i, 6*j+k, 6*(j+1)+k, 6*(j+1)+i)
          for j in range(4) for i, k in cyclic(tuple(range(6)))]
OPEN = PANELS[6]
PATCHES = [d[:6] for d in DOUBLE] + [p for p in PANELS if p != OPEN]
GRAPH = {tuple(sorted(e)) for p in PANELS for e in cyclic(p)}
GRAPH.update(tuple(sorted(e)) for d in DOUBLE for e in cyclic(d[:6]))
ORIGIN = (0, 0, 0)


def det(a, b, c, d):
    x, y, z = (b[i] - a[i] for i in range(3))
    u, v, w = (c[i] - a[i] for i in range(3))
    r, s, t = (d[i] - a[i] for i in range(3))
    return x*(v*t-w*s) + y*(w*r-u*t) + z*(u*s-v*r)


@cache
def volume(t):
    return det(*(POINTS[i] for i in t))


def verify_hull():
    facets = set()
    for t in combinations(range(len(POINTS)), 3):
        a, b, c = (POINTS[i] for i in t)
        values = [det(a, b, c, d) for d in POINTS]
        if min(values) < 0 < max(values):
            continue
        assert max(values) > min(values)  # No collinear triple.
        assert det(a, b, c, ORIGIN) * sum(values) > 0
        facets.add(frozenset(i for i, s in enumerate(values) if not s))
    expected = [tuple(d[i] for i in t) for d in DOUBLE for t in TARGET]
    expected += [p for p in PANELS if p != OPEN]
    expected += [(POLE, a, b) for a, b in cyclic(OPEN)]
    assert facets == set(map(frozenset, expected))
    # Every listed point is a vertex, each step around each panel is a true edge.
    for i in range(len(POINTS)):
        assert set.intersection(*(set(f) for f in facets if i in f)) == {i}
    for t in expected:
        assert all(sum({a, b} <= f for f in facets) == 2 for a, b in cyclic(t))
    six_volume = sum(abs(det(ORIGIN, POINTS[t[0]], POINTS[a], POINTS[b]))
                     for t in expected for a, b in zip(t[1:], t[2:]))
    print(f"Hull: {len(POINTS)} vertices, {len(facets)} facets, "
          f"{sum(len(f)==4 for f in facets)} quadrilaterals, 6V = {six_volume}.")
    return six_volume


def local_meshes():
    rows, _ = read_table()
    result = []
    for d in DOUBLE:
        def value(t):
            return volume(tuple(d[i] for i in t)+(POLE,))
        sign = 1 if value(TARGET[0]) > 0 else -1
        assert all(sign*value(t) > 0 for t in TARGET)
        assert all(value(t) != 0 for t in TRIPLES)
        signs = {signed_index(t) * (1 if sign*value(t)>0 else -1) for t in TRIPLES}
        row = next(i for i, r in enumerate(rows) if r <= signs)
        candidates = sorted(fillings(rows[row], 5),
                            key=lambda m: (len(m), sorted(tuple(sorted(c)) for c in m)))
        possible = set().union(*(feasible(m) for m in candidates))
        bad = unsafe(possible, 6)
        result.append((candidates, bad))
        print(f"Hexagon {d[:6]}: row {row+1}, {len(candidates)} fillings, "
              f"{len(bad)} unsafe contact sets.")
    return result


def active(face, color):
    return tuple(i for i, (u, v) in enumerate(cyclic(face))
                 if color[u] != color[v])


def forest(color):
    # Union-find detects monochromatic cycles.
    parent = list(range(30))

    def root(v):
        while v != parent[v]:
            v = parent[v]
        return v

    for u, v in GRAPH:
        if color[u] == color[v]:
            a, b = root(u), root(v)
            if a == b:
                return False
            parent[a] = b
    return True


def coloring(ends, local):
    # Explicit witnesses, in the order of the 30 vertices of the patch graph.
    colors = {
        (0, 1): "100100010010001111010100110110",
        (0, 2): "001101010101010010011011010000",
        (0, 3): "001101010101110010011011010000",
        (1, 2): "110101000001011110101010011001",
        (1, 3): "110101000001111110101010011001",
        (2, 3): "110101000001101110101010011001",
    }
    color = list(map(int, colors[ends]))
    assert len(color) == 30 and set(color) == {0, 1}
    assert active(OPEN, color) == ends
    assert forest(color)
    for j, (_, bad) in enumerate(local):
        marked = active(PATCHES[j], color)
        # In each hexagon the first-row disjunction asks for one of the
        # first three edges to be inactive.
        assert not {0, 1, 2}.issubset(marked)
        assert marked not in bad
    return color


def visits(index, color, local):
    """All usable pairings with one explicit list of tetrahedra for each."""
    f = PATCHES[index]
    ports = active(f, color)
    assert ports
    if index < 2:
        meshes = local[index][0]
        labels = DOUBLE[index]
        pole = 8
    else:
        meshes = [frozenset((cell(4, 0, 1, 2), cell(4, 0, 2, 3))),
                  frozenset((cell(4, 0, 1, 3), cell(4, 1, 2, 3)))]
        labels = f+(POLE,)
        pole = 4
    sides = tuple(tuple(sorted(e)) for e in cyclic(f))
    options = []
    for matching in pairings(ports):
        for mesh in meshes:
            graph = geometry_graph(mesh, len(f), pole)
            paths = find_paths(graph, matching)
            if paths is None:
                continue
            block = []
            for (a, b), path in zip(sorted(matching), paths):
                order = [cell(*(labels[i] for i in graph[0][j])) for j in path]
                block.append((sides[a], sides[b], order))
            options.append(block)
            break
    assert options
    return options


def traversal(ends, local):
    color = coloring(ends, local)
    options = [visits(i, color, local) for i in range(len(PATCHES))]
    sides = [tuple(sorted(e)) for e in cyclic(OPEN)]
    start, stop = (sides[i] for i in ends)
    for blocks in product(*options):
        incident = defaultdict(list)
        for block in blocks:
            for u, v, cells in block:
                incident[u].append((v, cells))
                incident[v].append((u, cells[::-1]))
        assert all(len(z) == (1 if k in (start, stop) else 2)
                   for k, z in incident.items())
        at, previous = start, None
        order = []
        used = set()
        while at != stop:
            assert at not in used
            used.add(at)
            nxt, path = next((v, p) for v, p in incident[at] if v != previous)
            order.extend(path)
            previous, at = at, nxt
        if len(used)+1 == len(incident):
            assert {POLE, *start} <= order[0] and {POLE, *stop} <= order[-1]
            return order, color
    raise AssertionError("No order found")


def circuits():
    """Signed minimal affine dependences, including every planar quadruple."""
    def twice_area(t, i, j):
        a, b, c = (POINTS[k] for k in t)
        return ((b[i]-a[i])*(c[j]-a[j]) - (b[j]-a[j])*(c[i]-a[i]))

    forbidden = defaultdict(set)
    counts = defaultdict(int)
    for size in (4, 5):
        for sites in combinations(range(len(POINTS)), size):
            facets = [sites[:i]+sites[i+1:] for i in range(size)]
            if size == 4:
                if volume(sites):
                    continue
                for u, v in combinations(range(3), 2):
                    minors = [twice_area(t, u, v) for t in facets]
                    if all(minors):
                        break
                assert all(minors)
            else:
                minors = list(map(volume, facets))
                if not all(minors):
                    continue
            weights = [(-1)**i*q for i, q in enumerate(minors)]
            assert sum(weights) == 0
            assert all(sum(w*POINTS[j][axis] for w, j in zip(weights, sites)) == 0
                       for axis in range(3))
            pos = cell(*(j for w, j in zip(weights, sites) if w > 0))
            neg = cell(*(j for w, j in zip(weights, sites) if w < 0))
            assert min(len(pos), len(neg)) == 2
            forbidden[pos].add(neg)
            forbidden[neg].add(pos)
            counts[size] += 1
    print(f"Affine circuits: {counts[4]} planar and {counts[5]} spatial.")
    return forbidden


def verify_order(order, forbidden, six_volume):
    assert len(order) == len(set(order))
    assert set.union(*(set(t) for t in order)) == set(range(len(POINTS)))
    assert all(len(t) == 4 and volume(tuple(sorted(t))) != 0 for t in order)
    assert sum(abs(volume(tuple(sorted(t)))) for t in order) == six_volume
    assert all(len(a & b) == 3 for a, b in zip(order, order[1:]))
    # A non-face intersection gives a signed circuit with parts in the two cells.
    cuts = {t: [cell(*s) for k in (2, 3) for s in combinations(t, k)] for t in order}
    for t, u in combinations(order, 2):
        assert all(b not in forbidden[a] for a in cuts[t] for b in cuts[u])


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--orders", action="store_true", help="print all six paths")
    args = parser.parse_args()
    v = verify_hull()
    local = local_meshes()
    exclusions = circuits()
    for ends in combinations(range(4), 2):
        order, color = traversal(ends, local)
        verify_order(order, exclusions, v)
        print(f"Ends {ends}: {len(order)} cells, color {''.join(map(str, color))}.")
        if args.orders:
            for t in order:
                print(*sorted(t))


if __name__ == "__main__":
    main()
