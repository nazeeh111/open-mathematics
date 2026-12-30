"""Exact certificates for seven openings, using only the standard library.

Run python3 -B check-seven.py CATALOGUE [--exhaustive]. Each catalogue row
contains record label, order, then three neighbors per vertex in cyclic order.
The optional search reconstructs even hypothetical single-flip duals.
"""
import argparse
import json
from collections import defaultdict
from itertools import combinations
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run with assertions enabled, without -O.")

HEIGHT, STEP = 131072, 2048
P = -1  # Apex. The empty tuple below closes an order through the opening.

# Each entry is keyed by (record, order, opening). The first tuple supplies
# two moves and three turn words. The second supplies one move and three
# turn words. The two-move choice works throughout the stacking segment.
ORDERS = {
    (26744, 48, 35): (((0, 5), (3, 11), (10958418, 6764114, 24724194)), ((14, 21), (25626594, 17502178, 41177210))),
    (36070, 48, 30): (((0, 1), (13, 17), (5577812, 38050900, 15730260)), ((4, 14), (7258994, 48584946, 46520562))),
    (36070, 48, 40): (((0, 1), (13, 17), (15730260, 5577812, 38050900)), ((4, 9), (39785330, 40833906, 14994162))),
    (1, 52, 14): (((0, 2), (11, 20), (237676102, 208186186, 65308614)), ((23, 27), (52866602, 54398522, 214547516))),
    (5, 54, 23): (((0, 5), (7, 11), (438949902, 443074574, 322390754)), ((14, 21), (306913122, 323162082, 96354426))),
    (9, 54, 34): (((0, 1), (16, 20), (316090170, 153458388, 315860794)), ((8, 15), (345671622, 383159146, 383428578))),
    (9, 54, 42): (((0, 1), (17, 20), (324478778, 59050468, 346896506)), ((8, 19), (345671622, 383428578, 371140410))),
}


def plane_graph(n, data):
    assert len(data) == 3*n
    graph = [data[3*i:3*i+3] for i in range(n)]
    for i, adj in enumerate(graph):
        assert len(set(adj)) == 3 and i not in adj
        assert all(0 <= j < n and i in graph[j] for j in adj)
    # Number the orbits of the oriented face walk by first encountered dart.
    index = {}
    m = 0
    for i, adj in enumerate(graph):
        for j in adj:
            if (i, j) in index:
                continue
            a, b = i, j
            while (a, b) not in index:
                index[a, b] = m
                order = graph[b]
                a, b = b, order[(order.index(a)+1) % 3]
            assert (a, b) == (i, j)
            m += 1
    assert 2*m == n+4
    triangles = [tuple(sorted(index[i, j] for j in adj)) for i, adj in enumerate(graph)]
    assert len(set(triangles)) == n
    edges = defaultdict(list)
    for i, tri in enumerate(triangles):
        assert len(set(tri)) == 3
        for e in combinations(tri, 2):
            edges[e].append(i)
    assert len(edges) == 3*n//2
    assert all(len(owners) == 2 and owners[1] in graph[owners[0]]
               for owners in edges.values())
    return graph, triangles, edges


def normal(a, b, c):
    """Cofactors of the last row in a homogeneous four-point determinant."""
    u, v, w, r = a
    x, y, z, s = b
    i, j, k, t = c
    uv, uw, ur = u*y-v*x, u*z-w*x, u*s-r*x
    vw, vr, wr = v*z-w*y, v*s-r*y, w*s-r*z
    return (-(vw*t-vr*k+wr*j), uw*t-ur*k+wr*i,
            -(uv*t-ur*j+vr*i), uv*k-uw*j+vw*i)


def dot(a, b):
    return sum(i*j for i, j in zip(a, b))


def area(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def tips(edge, faces, triangles):
    i, j = faces
    a, = set(triangles[i]).difference(edge)
    b, = set(triangles[j]).difference(edge)
    return a, b


def geometry(cap, triangles, edges, opening):
    """Certify Q, the two general-position endpoints and all intermediate stackings."""
    m = len(cap)
    assert m*2 == len(triangles)+4
    assert all(len(p) == 3 and all(type(x) is int for x in p) for p in cap)
    assert all(0 <= z < HEIGHT for x, y, z in cap)
    assert tuple(i for i, p in enumerate(cap) if p[2] == 0) == triangles[opening]
    Q = {i: (x, y, 1, HEIGHT-z) for i, (x, y, z) in enumerate(cap)}
    apex = {s: (s, 0, 0, STEP) for s in (-1, 0, 1)}
    changes = []
    for tri in combinations(range(m), 3):
        h = normal(*(Q[i] for i in tri))
        assert all(dot(h, Q[i]) for i in range(tri[-1]+1, m))
        a, b = (dot(h, apex[s]) for s in (-1, 1))
        assert a and b
        if a*b < 0:
            assert a+b == 0
            changes.append(tri)
    assert len(changes) == 1
    # Every named triangle is a strict support. There are 2m-4 distinct
    # such faces, so this is the entire hull boundary.
    for i, tri in enumerate(triangles):
        h = normal(*(Q[j] for j in tri))
        signs = [dot(h, Q[j]) for j in Q if j not in tri]
        assert min(signs) > 0 or max(signs) < 0
        for p in apex.values():
            value = dot(h, p)
            assert value and (value*signs[0] < 0) == (i == opening)
    free = {}
    for s in (-1, 0, 1):
        # Scale the projection onto the opening plane by HEIGHT times STEP.
        xy = [(STEP*x+s*z, STEP*y) for x, y, z in cap]
        free[s] = set()
        for e, pair in edges.items():
            if opening in pair:
                continue
            u, v = e
            c, d = tips(e, pair, triangles)
            assert area(xy[u], xy[v], xy[c])*area(xy[u], xy[v], xy[d]) < 0
            a = area(xy[c], xy[d], xy[u])
            b = area(xy[c], xy[d], xy[v])
            assert s == 0 or a*b != 0
            if a*b < 0:
                free[s].add(e)
    assert free[0] == free[-1] < free[1]
    changed, = free[1] - free[-1]
    c, d = tips(changed, edges[changed], triangles)
    assert {c, d} < set(changes[0]) <= {c, d, *changed}
    center, = set(changes[0]) & set(changed)
    assert sum(center in t for t in triangles) > 4
    return Q, apex, free, changes[0], changed


def cone(tri):
    return (P, *tri)


def cell_orders(points, opening, triangles, edges, moves, words, free, contacts):
    """Check real cells, shared triangular faces and one Hamiltonian path per turn."""
    assert set(moves) <= free and len(set(moves)) == len(moves)
    cells = {cone(t) for i, t in enumerate(triangles) if i != opening}
    middle_paths = []
    for edge in moves:
        a, b = edge
        pair = edges[edge]
        c, d = tips(edge, pair, triangles)
        five = [points[v] for v in (P, a, b, c, d)]
        coeff = []
        for i in range(5):
            t = five[:i]+five[i+1:]
            coeff.append((-1)**i * dot(normal(*t[:3]), t[3]))
        assert all(x*coeff[0] > 0 for x in coeff[:3])
        assert all(x*coeff[0] < 0 for x in coeff[3:])
        for j in pair:
            cells.remove(cone(triangles[j]))
        chain = [tuple(sorted((v, w, c, d))) for v, w in ((P, a), (a, b), (b, P))]
        assert not set(chain) & cells
        cells.update(chain)
        middle_paths.append(chain)
    assert len(cells) == len(triangles)-1+len(moves)
    owners = defaultdict(list)
    for cell in cells:
        for tri in combinations(cell, 3):
            owners[tri].append(cell)
    boundary = {t for i, t in enumerate(triangles) if i != opening}
    boundary |= {cone(e) for e in contacts}
    assert {f for f, t in owners.items() if len(t) == 1} == boundary
    for tri, incident in owners.items():
        h = normal(*(points[j] for j in tri))
        signs = []
        for t in incident:
            x, = set(t) - set(tri)
            signs.append(dot(h, points[x]))
        assert all(signs) and len(incident) <= 2
        if len(incident) == 2:
            assert signs[0]*signs[1] < 0
    for k, bits in enumerate(words):
        graph = {cell: set() for cell in cells}
        graph[()] = set()

        def link(u, v):
            assert v not in graph[u] and u != v
            if u and v:
                assert len(set(u) & set(v)) == 3
            graph[u].add(v)
            graph[v].add(u)

        used = set()
        for e in edges:
            if e in moves or not ((bits >> e[0]) ^ (bits >> e[1])) & 1:
                continue
            ends = list(owners[cone(e)])
            if e in contacts:
                ends.append(())
                used.add(e)
            assert len(ends) == 2
            link(*ends)
        for u, v, w in middle_paths:
            link(u, v)
            link(v, w)
        assert used == set(contacts)-{contacts[k]}
        assert all(len(ls) == 2 for ls in graph.values())
        # Follow the actual cell order, starting at the virtual opening.
        previous, u = (), min(graph[()])
        order = set()
        while u:
            assert u not in order
            order.add(u)
            nxt, = graph[u] - {previous}
            previous, u = u, nxt
        assert order == cells


def switched_dual(graph, triangles, opening, pair):
    """Model a formal strict flip. The middle cell forces both its incident edges."""
    first, last = pair
    a, b = sorted(set(triangles[first]) & set(triangles[last]))
    assert opening not in pair

    def side_cell(i, j):
        # Reuse first for the outside faces containing a, last for those containing b.
        if i not in pair:
            return i
        shared = set(triangles[i]) & set(triangles[j])
        assert len(shared & {a, b}) == 1
        return first if a in shared else last

    n = len(graph)
    adj = [set() for _ in range(n+1)]
    for i, neighbors in enumerate(graph):
        for j in neighbors:
            if i < j and [i, j] != pair:
                u, v = side_cell(i, j), side_cell(j, i)
                adj[u].add(v)
                adj[v].add(u)
    # The edge first-last would close a proper three-cycle, so omit it.
    for v in pair:
        adj[v].add(n)
        adj[n].add(v)
    assert all(len(row) == 3 for row in adj[:-1]) and len(adj[n]) == 2
    at_opening = tuple(side_cell(i, opening) for i in graph[opening])
    assert set(at_opening) == adj[opening]
    return adj, at_opening


def turn_mask(adj, opening, at_opening):
    """Enumerate complements of perfect matchings on the degree-three vertices."""
    links = [sum(1 << v for v in row) for row in adj]
    left = sum(1 << i for i, row in enumerate(adj) if len(row) == 3)
    off = [0]*len(adj)
    choices = {1 << v: 1 << j for j, v in enumerate(at_opening)}
    answer = 0

    def visit(todo):
        nonlocal answer
        if not todo:
            turn = choices[off[opening]]
            if answer & turn:
                return
            u = opening
            incoming = 0
            length = 0
            while True:
                length += 1
                exits = links[u] & ~off[u] & ~incoming
                incoming = 1 << u
                u = (exits & -exits).bit_length()-1
                if u == opening:
                    break
            if length == len(adj):
                answer |= turn
            return
        rest = todo
        best = 4
        while rest:
            i = (rest & -rest).bit_length()-1
            rest &= rest-1
            available = links[i] & todo
            size = available.bit_count()
            if not size:
                return
            if size < best:
                best, pivot, options = size, i, available
                if size == 1:
                    break
        while options and answer != 7:
            j = (options & -options).bit_length()-1
            options &= options-1
            off[pivot], off[j] = 1 << j, 1 << pivot
            visit(todo ^ (1 << pivot) ^ (1 << j))
    visit(left)
    return answer


def exhaustive_candidates(graph, triangles, opening, edges):
    assert turn_mask(graph, opening, graph[opening]) == 0
    selected = set()
    for e, pair in edges.items():
        if opening not in pair:
            adj, ports = switched_dual(graph, triangles, opening, pair)
            if turn_mask(adj, opening, ports) == 7:
                selected.add(e)
    return selected


def run(catalogue, exhaustive=False):
    data = {}
    for line in Path(catalogue).read_text().splitlines():
        if not line.strip():
            continue
        label, n, *raw = map(int, line.split())
        assert (label, n) not in data
        data[label, n] = raw
    rows = json.loads(Path(__file__).with_name("singular.json").read_text())
    seen = set()
    for row in rows:
        key = (row["label"], row["n"], row["F"])
        assert key in ORDERS and key not in seen
        seen.add(key)
        label, n, opening = key
        graph, triangles, edges = plane_graph(n, data[label, n])
        Q, apex, free, triple, gain = geometry(row["cap"], triangles, edges, opening)
        candidates = set(map(tuple, row["candidates"]))
        assert candidates and len(candidates) == len(row["candidates"])
        assert all(e in edges and opening not in edges[e] for e in candidates)
        assert not candidates & free[-1] and candidates & free[1] == {gain}
        contacts = tuple(tuple(sorted(set(triangles[i]) & set(triangles[opening])))
                         for i in graph[opening])
        (e, f, two), (g, one) = ORDERS[key]
        assert g == gain
        sets = [set(v) | set(tips(v, edges[v], triangles)) for v in (e, f, g)]
        assert all(a.isdisjoint(b) for a, b in combinations(sets, 2))
        assert set(triangles[opening]).isdisjoint(sets[0] | sets[1])
        for s in (-1, 0, 1):
            cell_orders({**Q, P: apex[s]}, opening, triangles, edges,
                        (e, f), two, free[s], contacts)
        cell_orders({**Q, P: apex[1]}, opening, triangles, edges,
                    (g,), one, free[1], contacts)
        if exhaustive:
            assert exhaustive_candidates(graph, triangles, opening, edges) == candidates
        print(key, "candidates", len(candidates), "crossing", triple,
              "free", len(free[-1]), "to", len(free[1]), "added", gain, flush=True)
    assert seen == set(ORDERS)
    print("Seven fixed polytopes, fourteen general-position stackings and 84 marked orders passed.")
    if exhaustive:
        print("All seven original duals and all formal strict single exchanges checked.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("catalogue", type=Path, help="file of rotation rows")
    parser.add_argument("--exhaustive", action="store_true",
                        help="reconstruct all common single-move candidates from scratch")
    args = parser.parse_args()
    run(args.catalogue, args.exhaustive)
