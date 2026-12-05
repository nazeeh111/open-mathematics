"""Exact bridge absorption by strict and boundary-flat moves on polygonal hulls.

A noncofacial pair in a cone gives an interior spoke with circular link.
Deleting bridges in its planar subcubic dual leaves biconnected components
and isolated cells. At a bridge adjacent to a cyclic component the section
triangle has all three sides on the boundary and its entire plane section
equals the triangle. The opposite tips meet its interior or the relative
interior of one side. In the latter case the supporting facet contains the
four triangle-side and tip endpoints. The local union is a pyramid whose
boundary base switches diagonals. Only the triangles across those two
boundary half-faces change; no surrounding tetrahedron abuts them.

The flat replacement cells share one face. A cyclic input endpoint has
exactly two internal contacts, one for each of the two surviving sides of
the interface triangle, hence one at each new owner. A path between these
two contacts that avoids the removed endpoint exists in its biconnected
block, so the new internal edge is on a cycle. Deleting either new owner
leaves the old block-minus-endpoint attached to the other. Deleting another
node leaves every residual component attached to at least one new owner
because it previously had a path to the old endpoint after that deletion.
The intact pair joins these attachments. This works on either side when
cyclic; a singleton adds nothing. All other bridges persist. In a planar
embedding the two sides attach on opposite sides of the new edge. Each side
has at most two ports and can be reflected to align them.

For these small integer examples the code independently verifies legality
by membership in a complete affine-circuit enumeration, planarity by a
genus-zero rotation system, and biconnectivity by every vertex deletion.
"""

import sys
from collections import Counter
from itertools import permutations, product
from pathlib import Path
from runpy import run_path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from two_facets import facets

oracle = run_path(str(HERE / "enumerate.py"))


def dual(mesh):
    return {t: {u for u in mesh if len(t & u) == 3} for t in mesh}


def component(graph, start, drop_vertex=None, drop_edges=frozenset()):
    seen = {start}
    stack = [start]
    while stack:
        x = stack.pop()
        for y in graph[x] - seen:
            if y != drop_vertex and frozenset((x, y)) not in drop_edges:
                seen.add(y)
                stack.append(y)
    return seen


def cut_data(graph):
    bridges = {
        frozenset((x, y))
        for x, A in graph.items()
        for y in A
        if tuple(sorted(x)) < tuple(sorted(y))
        if y not in component(graph, x, drop_edges={frozenset((x, y))})
    }
    parts = []
    remaining = set(graph)
    while remaining:
        block = component(graph, next(iter(remaining)), drop_edges=bridges)
        parts.append(block)
        remaining -= block
    return bridges, parts


def biconnected(graph, part):
    if len(part) < 3:
        return False
    for v in part:
        start = next(iter(part - {v}))
        reached = {start}
        todo = [start]
        for u in todo:
            add = (graph[u] & part) - reached - {v}
            reached.update(add)
            todo.extend(add)
        if len(reached) != len(part) - 1:
            return False
    return True


def planar(graph):
    # Enumerate cyclic rotations, fix the first neighbor and quotient the
    # global reflection once. Connected rotation systems with Euler
    # characteristic 2 certify a cellular embedding on the sphere.
    nodes = sorted(graph, key=sorted)
    adj = [sorted(nodes.index(y) for y in graph[x]) for x in nodes]
    choices = []
    mirrored = False
    for row in adj:
        if not row:
            return len(nodes) == 1
        rotations = [(row[0], *p) for p in permutations(row[1:])]
        if not mirrored and len(row) >= 3:
            rotations = [p for p in rotations if p[1] < p[-1]]
            mirrored = True
        choices.append(rotations)
    edges = sum(map(len, adj)) // 2
    for rot in product(*choices):
        seen = set()
        count = 0
        for i in range(len(nodes)):
            for j in adj[i]:
                if (i, j) in seen:
                    continue
                a, b = i, j
                count += 1
                while (a, b) not in seen:
                    seen.add((a, b))
                    row = rot[b]
                    a, b = b, row[(row.index(a) + 1) % len(row)]
        if len(nodes) - edges + count == 2:
            return True
    return False


def absorb(points, allowed, mesh, facets_of_hull):
    graph = dual(mesh)
    start_bridges, parts = cut_data(graph)
    assert all(len(p) == 1 or biconnected(graph, p) for p in parts)
    assert planar(graph)
    if not any(len(p) > 1 for p in parts):
        return None
    moves = []
    while True:
        graph = dual(mesh)
        bridges, parts = cut_data(graph)
        if not bridges:
            break
        core = max(
            parts, key=lambda p: (len(p), tuple(sorted(tuple(sorted(t)) for t in p)))
        )
        assert biconnected(graph, core)
        frontier = sorted(
            ((x, y) for x in core for y in graph[x] if y not in core),
            key=lambda pair: tuple(tuple(sorted(t)) for t in pair),
        )
        x, y = frontier[0]
        assert frozenset((x, y)) in bridges
        seam = x & y
        axis = x ^ y
        new = {axis | (seam - {v}) for v in seam}
        dropped = {
            c for c in new if not oracle["orient"](*(points[j] for j in sorted(c)))
        }
        new -= dropped
        assert len(new) in (2, 3)
        other = next(p for p in parts if y in p)
        if len(new) == 2:
            (flat,) = dropped
            assert any(flat <= f for f in facets_of_hull)
            vertices = sorted(flat)
            weights = oracle["minimal_dependence"]([points[j] for j in vertices])
            assert weights
            assert {
                frozenset(v for v, w in zip(vertices, weights) if w > 0),
                frozenset(v for v, w in zip(vertices, weights) if w < 0),
            } == {axis, flat & seam}
            # The two former core neighbors transfer to different sides.
            contacts = graph[x] & core
            assert len(contacts) == 2
            owners = {next(c for c in new if len(c & h) == 3) for h in contacts}
            assert owners == new
            if len(other) > 1:
                right_ports = graph[y] & other
                assert len(right_ports) == 2
                assert {
                    next(c for c in new if len(c & h) == 3) for h in right_ports
                } == new
        nxt = (mesh - {x, y}) | new
        assert nxt in allowed
        other_graph = dual(nxt)
        after, merged = cut_data(other_graph)
        core_new = (core | other) - {x, y} | new
        assert core_new in merged and biconnected(other_graph, core_new)
        assert len(after) == len(bridges) - 1 and planar(other_graph)
        moves.append((x, y, new))
        mesh = nxt
    assert len(moves) == len(start_bridges) and biconnected(graph, set(graph))
    return mesh, moves


def run(label, points):
    tets, compat, interior, inc = oracle["complex_data"](points)
    allowed = {
        frozenset(frozenset(tets[i]) for i in m)
        for m in oracle["triangulations"](compat, interior, inc)
    }
    cofaces = set(facets(points))
    stats = Counter()
    example = None
    for m in sorted(allowed, key=lambda m: sorted(tuple(sorted(t)) for t in m)):
        apexes = set.intersection(*map(set, m))
        noncofacial = {
            a
            for a in apexes
            if any(
                not any({a, b} <= f for f in cofaces)
                for b in range(len(points))
                if a != b
            )
        }
        stats["total"] += 1
        if apexes:
            stats["cone"] += 1
            if noncofacial:
                stats["inner_cone"] += 1
        graph = dual(m)
        _, blocks = cut_data(graph)
        if not all(len(p) == 1 or biconnected(graph, p) for p in blocks) or not planar(
            graph
        ):
            assert not apexes
            stats["unsuitable_initial_dual"] += 1
            continue
        out = absorb(points, allowed, m, cofaces)
        if out is None:
            assert not noncofacial
            stats["tree"] += 1
            # This optional extension tests whether one strict first move
            # supplies the missing cyclic core even in an arbitrary tree mesh.
            for edge in cut_data(graph)[0]:
                x, y = edge
                seam, axis = x & y, x ^ y
                changed = {axis | (seam - {v}) for v in seam}
                nbr = (m - {x, y}) | changed
                if nbr in allowed:
                    assert absorb(points, allowed, nbr, cofaces) is not None
                    stats["tree_with_strict_seed"] += 1
                    break
            continue
        finished, moves = out
        stats["with_cycle"] += 1
        if {len(repl) for x, y, repl in moves} == {2, 3}:
            stats["both_moves"] += 1
        for x, y, repl in moves:
            stats[len(repl)] += 1
        if (
            moves
            and noncofacial
            and any(len(repl) == 2 for x, y, repl in moves)
            and not example
        ):
            example = (next(iter(noncofacial)), m, moves, finished)
    print(label, dict(stats))
    return stats, example


if __name__ == "__main__":
    cube = list(product((0, 1), repeat=3))
    st, example = run("cube", cube)
    assert st == {
        "total": 74,
        "with_cycle": 72,
        "cone": 60,
        "inner_cone": 60,
        "tree": 2,
        "tree_with_strict_seed": 2,
        2: 120,
    }
    apex, m, moves, finished = example
    assert apex == 4 and len(moves) == 1
    ((x, y, new),) = moves
    assert {x, y} == {frozenset((1, 2, 3, 4)), frozenset((0, 1, 2, 4))}
    assert new == {frozenset((0, 1, 3, 4)), frozenset((0, 2, 3, 4))}
    assert all(len(row) == 2 for row in dual(finished).values())
    print(
        "Cube: flat diagonal 12 to 03 turns a five-cycle with one leaf into a six-cycle."
    )
    mixed = [tuple(4 * t for t in v) for v in cube]
    mixed[-1] = (5, 6, 5)
    stats, _ = run("cube with one displaced corner", mixed)
    assert (
        stats["total"] == 92
        and stats["with_cycle"] == 63
        and stats[2] == 27
        and stats[3] == 30
    )
    assert stats["both_moves"] == 9 and stats["cone"] == stats["inner_cone"] == 26
    prism = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 0, 0), (1, 0, 1)]
    counts, _ = run("triangular prism", prism)
    assert (
        counts["tree"] == counts["total"] == 6 and not counts["tree_with_strict_seed"]
    )
    counts, _ = run(
        "square pyramid", [(0, 0, 0), (2, 0, 0), (2, 2, 0), (0, 2, 0), (1, 1, 2)]
    )
    assert (
        counts["tree"] == counts["total"] == 2 and not counts["tree_with_strict_seed"]
    )
