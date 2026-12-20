"""Construct the cone meshes in the triangle transversal theorem.

Input consists of cyclic *unsplit* facet lists of a convex three-polytope.
Only the labels (integers) and the face structure are used. The tetrahedra
are valid for each convex realization of this map. Python 3.10 or newer.
"""
from argparse import ArgumentParser
from collections import defaultdict
from itertools import combinations, pairwise, product
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "simple"))
from cone import (assemble, disk_at, edge, incidence, perimeter, require,
                  single_circuit, triangulate)
from girth import peel


def triangles(graph):
    return [((u, v), (u, w), (v, w))
            for u in sorted(graph)
            for v in sorted(graph[u]) if u < v
            for w in sorted(graph[u] & graph[v]) if v < w]


def cover(cycles):
    """A shortest transversal up to size two, or None."""
    if not cycles:
        return ()
    candidate = None
    for e in cycles[0]:
        leftover = [t for t in cycles if e not in t]
        if not leftover:
            return (e,)
        for f in leftover[0]:
            if all(f in t for t in leftover):
                candidate = (e, f)
    return candidate


def polygon_dual(disk):
    owners = defaultdict(list)
    for i, polygon in enumerate(disk):
        for side in perimeter(polygon):
            owners[side].append(i)
    require(all(len(q) in (1, 2) for q in owners.values()), "bad disk")
    adj = [[] for _ in disk]
    for side, pair in owners.items():
        if len(pair) == 2:
            a, b = pair
            adj[a].append((b, side))
            adj[b].append((a, side))
    return owners, adj


def path_edges(adj, source, target):
    links = {source: None}
    queue = [source]
    for u in queue:
        if u == target:
            break
        for v, e in adj[u]:
            if v not in links:
                queue.append(v)
                links[v] = u, e
    result = set()
    while target != source:
        target, e = links[target]
        result.add(e)
    return result


def parity(disk, rim, neighbors, order, removed=(), ports=(), demand=()):
    """Connected parity subgraph, with optional lifting over one or two edges.

    Arbitrary demands are for the chordless case without deletions. Polygon
    numbers are local to the disk, and the two optional ports are rim edges.
    """
    owners, adj = polygon_dual(disk)
    require(len(ports) in (0, 2) and len(set(ports)) == len(ports) and
            all(len(owners[e]) == 1 for e in ports), "bad rim ports")
    require(not removed or (not ports and not demand), "lifting has free ends")
    ends = list(demand) + [owners[e][0] for e in ports]
    if len(removed) == 2:
        a, b = (owners[e] for e in removed)
        if set(a).isdisjoint(b):
            ends = [a[0], b[0]]
    require(len(ends) % 2 == 0, "odd total demand")
    selected = set()
    for i in range(0, len(ends), 2):
        selected ^= path_edges(adj, ends[i], ends[i+1])
    done = set(rim)
    for v in reversed(order):
        edges = {edge(v, w) for w in neighbors[v]}
        earlier = {edge(v, w) for w in neighbors[v] & done}
        require(len(earlier) <= 3, "invalid peeling order")
        if len(earlier - selected) > 1:
            # The switch uses the whole dual circuit. Ignored edges
            # count only at the final step, when they are forced in.
            selected ^= edges | {e for e in removed if v in e}
        require(len(earlier - selected) <= 1, "omission count")
        done.add(v)
    expected = {i for i in ends if ends.count(i) % 2}
    require(odd_nodes(adj, selected) == expected, "switch changed parity")
    for e in removed:
        if e not in selected:
            selected.add(e)
            expected ^= set(owners[e])
    require(odd_nodes(adj, selected) == expected, "endpoint transfer")
    require(connected(adj, selected), "disconnected spanning subgraph")
    odds = odd_nodes(adj, selected)
    if removed:
        require(len(odds) <= 2, "too many odd vertices after expansion")
    return selected


def connected(adj, selected):
    visited = {0}
    stack = [0]
    while stack:
        for w, e in adj[stack.pop()]:
            if w not in visited and e in selected:
                visited.add(w)
                stack.append(w)
    return len(visited) == len(adj)


def odd_nodes(adj, selected):
    return {i for i, row in enumerate(adj)
            if sum(e in selected for _, e in row) % 2}


def trim(adj, selected):
    """At an odd vertex of degree >= 3 remove a nonbridge."""
    while odds := odd_nodes(adj, selected):
        require(len(odds) == 2, "invalid free-end trail")
        if all(sum(e in selected for _, e in adj[v]) == 1 for v in odds):
            break
        chosen = next(e for v in sorted(odds) for _, e in adj[v]
                      if e in selected and connected(adj, selected - {e}))
        selected.remove(chosen)
    return sorted(odds)


def realize(p, disk, selected, ports=()):
    """Noncrossing polygon passages. The two dummy edges stay distinct."""
    if len(disk) == 1 and not ports:
        row = disk[0]
        return dict(apex=p, tetrahedra=[(p, row[0], u, v)
                                       for u, v in pairwise(row[1:])],
                    cycle=False, ports=[])
    selected = set(selected)
    owners, adj = polygon_dual(disk)
    artificial = {}
    if not ports:
        for i in trim(adj, selected):
            artificial[i] = next(e for e in perimeter(disk[i]) if e not in selected)
    else:
        require(not (selected & set(ports)), "contact used internally")
        selected.update(ports)
    ends = list(ports) if ports else [(i,) for i in artificial]
    labels = []
    for i, row in enumerate(disk):
        labels.append([(i,) if e == artificial.get(i) else e
                       for e in perimeter(row) if e in selected or e == artificial.get(i)])
    require(all(row and len(row) % 2 == 0 for row in labels), "polygon parity")
    matching = single_circuit(labels + ([ends] if ends else []))
    cells = []
    uses = defaultdict(list)
    for i, row in enumerate(disk):
        def local(key):
            return artificial[i] if key == (i,) else key
        active = {local(e) for e in labels[i]}
        color = {}
        shade = 0
        for v, e in zip(row, perimeter(row)):
            color[v] = shade
            shade ^= int(e in active)
        pairs = [(local(a), local(b)) for a, b in matching[i]]
        for tri in triangulate(row, pairs, color):
            marked = [e for e in perimeter(tri) if color[e[0]] != color[e[1]]]
            require(len(marked) == 2, "monochromatic local triangle")
            for e in marked:
                uses[(i,) if e == artificial.get(i) else e].append(len(cells))
            cells.append((p, *tri))
    links = [[] for _ in cells]
    for e, row in uses.items():
        require(len(row) == (1 if e in ends else 2), "wrong contact multiplicity")
        if len(row) == 2:
            a, b = row
            links[a].append(b)
            links[b].append(a)
    start = uses[ends[0]][0] if ends else 0
    walk, seen = [start], {start}
    while True:
        choices = [i for i in links[walk[-1]] if i not in seen]
        if not choices:
            break
        walk.append(choices[0])
        seen.add(choices[0])
    require(len(walk) == len(cells), "disjoint subcircuits")
    if ends:
        require(walk[-1] == uses[ends[1]][0], "wrong end")
    else:
        require(start in links[walk[-1]], "cycle not closed")
    return dict(apex=p, tetrahedra=[cells[i] for i in walk],
                cycle=not ends, ports=list(ports))

def color_block(vertices, neighbors, color):
    """For a singleton or diamond, attach each color component at most once."""
    for shades in product(range(2), repeat=len(vertices)):
        paint = dict(zip(vertices, shades))
        unseen = set(vertices)
        feasible = True
        while unseen:
            root = unseen.pop()
            queue = [root]
            matches = internal = 0
            for v in queue:
                for u in neighbors[v]:
                    if paint.get(u) == paint[v]:
                        internal += 1
                        if u in unseen:
                            queue.append(u)
                            unseen.remove(u)
                    elif color.get(u) == paint[v]:
                        matches += 1
            if internal != 2 * len(queue) - 2 or matches > 1:
                feasible = False
                break
        if feasible:
            color.update(paint)
            return True
    return False


def color_component(piece, neighbors, color):
    if any(len(neighbors[v] & (piece | color.keys())) != 4 for v in piece):
        return False
    roots = []
    for v in sorted(piece):
        outside = [color[w] for w in neighbors[v] if w in color]
        if max(outside.count(0), outside.count(1)) >= 3:
            roots = [v]
            break
        for w in sorted(neighbors[v] & piece):
            tips = sorted(neighbors[v] & neighbors[w] & piece)
            if len(tips) == 2 and tips[1] not in neighbors[tips[0]]:
                roots = [v, w, *tips]
                break
        if roots:
            break
    if not roots:
        return False
    order = roots[:]
    seen = set(roots)
    for v in order:
        for u in sorted((neighbors[v] & piece) - seen):
            seen.add(u)
            order.append(u)
    for v in reversed(order[len(roots):]):
        restore(v, neighbors, color)
    return color_block(roots, neighbors, color)


def restore(v, neighbors, color):
    earlier = [color[w] for w in neighbors[v] if w in color]
    require(len(earlier) <= 3, "too many earlier neighbors")
    color[v] = int(earlier.count(1) <= 1)


def triangle_apex(p, disk, boundary, rim, neighbors, chords):
    """Try colorings with two rim changes, retaining all original sides."""
    order, core = peel(rim, neighbors)
    pieces = []
    while core:
        piece = [min(core)]
        core.remove(piece[0])
        for v in piece:
            more = neighbors[v] & core
            piece.extend(sorted(more))
            core -= more
        pieces.append(set(piece))
    ring = defaultdict(list)
    for a, b in boundary:
        ring[a].append(b)
        ring[b].append(a)
    route = [min(rim)]
    while len(route) < len(rim):
        route.append(next(v for v in sorted(ring[route[-1]]) if v not in route[-2:]))
    for i, j in combinations(range(len(route)), 2):
        red = set(route[i:j])
        if any((a in red) == (b in red) for a, b in chords):
            continue
        color = {v: int(v in red) for v in rim}
        if not all(color_component(J, neighbors, color) for J in pieces):
            continue
        for v in reversed(order):
            restore(v, neighbors, color)
        ports = [e for e in boundary if color[e[0]] != color[e[1]]]
        return dict(**assemble(p, disk, boundary, color), ports=ports, cycle=False,
                    method="color", core=sum(map(len, pieces)))


def trials(facets, avoid=None, force_cover=None):
    """Yield local certificate data. A single success suffices."""
    owners, incident = incidence(facets)
    graph = defaultdict(set)
    for u, v in owners:
        graph[u].add(v)
        graph[v].add(u)
    cycles = triangles(graph)
    transversal = cover(cycles) if force_cover is None else force_cover
    require(transversal is not None and len(transversal) <= 2 and
            all(set(t).intersection(transversal) for t in cycles),
            "no triangle transversal of size at most two")
    # In the proof an unavailable edge on the rim can be replaced by
    # another side of one of the triangles it covered.
    need = set(transversal)
    candidates = set(e for t in cycles for e in t)
    require(avoid is None or not cycles, "avoidance is for triangle-free input")
    for p in sorted(graph, key=lambda v: (len(graph[v]), v)):
        if p == avoid or len(graph[p]) not in (3, 4):
            continue
        disk, boundary, rim, neighbors = disk_at(facets, owners, incident, p)
        chords = {e for e in owners if set(e) <= rim} - set(boundary)
        if not chords:
            possible = sorted(e for e in candidates if p not in e and e not in boundary)
            fixed = need.intersection(possible)
            # Marked sides still in the disk are always retained for contraction.
            options = [e for e in possible if e not in fixed]
            for k in range(1 + len(need) - len(fixed)):
                for extra in combinations(options, k):
                    removed = sorted(fixed.union(extra))
                    kept = {v: set(adj) for v, adj in neighbors.items()}
                    for u, v in removed:
                        kept[u].remove(v)
                        kept[v].remove(u)
                    order, core = peel(rim, kept)
                    if not core:
                        yield (p, disk, boundary, rim, kept, order, removed)
                        break
                else:
                    continue
                break
        if (cycles and len(graph[p]) == 3 and
                any(len(facets[i]) == 3 for i in incident[p])):
            result = triangle_apex(p, disk, boundary, rim, neighbors, chords)
            if result is not None:
                yield result


def build(data, ports=()):
    if isinstance(data, dict):
        require(not ports, "fixed coloring has its own contacts")
        return data
    p, disk, boundary, rim, kept, order, removed = data
    selected = parity(disk, rim, kept, order, removed, ports)
    return dict(**realize(p, disk, selected, ports), method="parity",
                contracted=removed, peeling=order, rim=sorted(boundary))


def solve(facets, avoid=None, ports=()):
    data = next(trials(facets, avoid))
    return build(data, ports)


def cap_passage(cap, section, owner, flats, marks):
    """Replace the section owner by a path, retaining both required ports.

    The input consists of the true facets of the closed child except the
    section, the apex on the host, and precisely those section sides whose
    child support contains the apex. The caller checks the geometry.
    """
    rim_triangle = set(perimeter(list(section)))
    require(len(section) == 3 and set(flats) <= rim_triangle, "invalid section")
    require(set(marks) <= rim_triangle-set(flats) and
            len(set(marks)) == len(marks) <= 2, "invalid contacts")
    disk = [row for row in cap if set(perimeter(row)).isdisjoint(flats)]
    owners, _ = polygon_dual(disk)
    boundary = [e for e in owners if len(owners[e]) == 1]
    rim = set().union(*boundary)
    near = defaultdict(set)
    ring = defaultdict(list)
    for a, b in owners:
        near[a].add(b)
        near[b].add(a)
    for a, b in boundary:
        ring[a].append(b)
        ring[b].append(a)
    require(rim_triangle-set(flats) <= set(boundary), "lost contact")
    require(all(len(v) == 2 for v in ring.values()), "rim degree")
    route = [min(rim)]
    while len(route) < len(rim):
        route.append(next(v for v in sorted(ring[route[-1]]) if v not in route[-2:]))
        require(route[-1] not in route[:-1], "disconnected rim")
    order, core = peel(rim, near)
    require(not core, "the disk does not peel")
    chords = [e for e in owners if set(e) <= rim and e not in boundary]
    for i, j in combinations(range(len(route)), 2):
        red = set(route[i:j])
        if any((u in red) == (v in red) for u, v in chords+list(marks)):
            continue
        color = {v: int(v in red) for v in rim}
        for v in reversed(order):
            restore(v, near, color)
        data = assemble(owner, disk, boundary, color)
        ports = [e for e in boundary if color[e[0]] != color[e[1]]]
        if marks and marks[0] != ports[0]:
            ports.reverse()
            data["tetrahedra"].reverse()
        require(ports[:len(marks)] == list(marks), "wrong splice contacts")
        return dict(**data, ports=ports, cycle=False, method="cap",
                    peeling=order, rim=sorted(boundary))
    raise ValueError("no compatible rim coloring")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("input", type=Path)
    parser.add_argument("--avoid", type=int)
    parser.add_argument("--ports", type=int, nargs=4, metavar=("A", "B", "C", "D"))
    args = parser.parse_args()
    data = json.loads(args.input.read_text())
    marks = []
    if args.ports:
        a, b, c, d = args.ports
        marks = [edge(a, b), edge(c, d)]
    print(json.dumps(solve(data["facets"] if isinstance(data, dict) else data,
                           args.avoid, marks), indent=2))
