"""Construct a star six-edge-coloring from a square and doubled-edge cover.

Vertices are integers and edge IDs are their positions in the input. Supply
the vertices of each chosen square in cyclic order. Every degree-three vertex
outside the specified disjoint squares must belong to a parallel pair.
"""

from collections import defaultdict
from itertools import count

from pilot import accepts_constraints, direct_accepts, named_constraints


def incidence(edges):
    neighbors = defaultdict(list)
    for edge, (u, v) in edges.items():
        neighbors[u].append((v, edge))
        neighbors[v].append((u, edge))
    return neighbors


def vertex_components(neighbors):
    seen = set()
    for root in neighbors:
        if root in seen:
            continue
        seen.add(root)
        stack = [root]
        component = [root]
        while stack:
            for v, _ in neighbors[stack.pop()]:
                if v not in seen:
                    seen.add(v)
                    stack.append(v)
                    component.append(v)
        yield component


def walk(neighbors, root, skip=None):
    """Traverse a path or cycle by edge identity, possibly skipping a cut."""
    used = set() if skip is None else {skip}
    order = []
    vertex = root
    while True:
        step = next(((v, e) for v, e in neighbors[vertex] if e not in used), None)
        if step is None:
            return order, vertex == root
        vertex, edge = step
        order.append(edge)
        used.add(edge)


def cycle_word(length):
    if length <= 3:
        return list(range(length))
    if length == 5:
        return [0, 1, 0, 2, 3]
    blocks = {
        0: [],
        1: [0, 1, 2, 1],
        2: [0, 1, 2, 1] * 2,
    }
    tail = blocks[length % 3]
    return [0, 1, 2] * ((length - len(tail)) // 3) + tail


def color_standalone(bundles, colors):
    """Color the degree-two simple skeleton and then the extra copies."""
    if len(bundles) == 1:
        for color, edge in enumerate(next(iter(bundles.values()))):
            colors[edge] = color
        return

    base = {bundle[0]: pair for pair, bundle in bundles.items()}
    neighbors = incidence(base)
    root = next((v for v, ns in neighbors.items() if len(ns) == 1), next(iter(neighbors)))
    order, closed = walk(neighbors, root)
    word = cycle_word(len(order)) if closed else [i % 3 for i in range(len(order))]
    colors.update(zip(order, word, strict=True))

    extras = [(bundle[0], bundle[1]) for bundle in bundles.values() if len(bundle) == 2]
    if closed and len(order) == 5:
        for color, (_, extra) in enumerate(extras, 4):
            colors[extra] = color
    else:
        for base_edge, extra in extras:
            colors[extra] = colors[base_edge] + 3


def compress_threads(exterior, bundles, leaf, virtual_edge):
    partner = {}
    for (u, v), bundle in bundles.items():
        if len(bundle) == 2:
            partner[u] = (v, bundle)
            partner[v] = (u, bundle)

    singles = {edge: (u, v) for edge, (u, v) in exterior.items() if u not in partner
               or v != partner[u][0]}
    neighbors = incidence(singles)
    for u in partner:
        if not neighbors[u]:
            v = next(leaf)
            next_edge = next(virtual_edge)
            neighbors[u].append((v, next_edge))
            neighbors[v].append((u, next_edge))

    threads = {}
    reduced = {}
    used = set()
    for u in list(neighbors):
        if u in partner:
            continue
        for v, edge in neighbors[u]:
            if edge in used:
                continue
            singles_on_thread = [edge]
            doubles_on_thread = []
            used.add(edge)
            while v in partner:
                w, pair = partner[v]
                doubles_on_thread.append(pair)
                v, edge = neighbors[w][0]
                singles_on_thread.append(edge)
                used.add(edge)
            key = singles_on_thread[0]
            reduced[key] = (u, v)
            threads[key] = (singles_on_thread, doubles_on_thread)
    return reduced, threads


def color_reduced(rims, opposite, reduced):
    ports = {v for edge in rims.values() for v in edge}
    bit_edges = list(opposite)
    bit_edges.extend((u, v) for u, v in reduced.values() if u in ports and v in ports)
    constraints = incidence(dict(enumerate(bit_edges)))
    bit = {}
    for root in ports:
        if root in bit:
            continue
        bit[root] = 0
        stack = [root]
        while stack:
            u = stack.pop()
            for v, _ in constraints[u]:
                if v not in bit:
                    bit[v] = 1 - bit[u]
                    stack.append(v)
                else:
                    assert bit[u] != bit[v]

    colors = {edge: bit[u] if bit[u] == bit[v] else 2 for edge, (u, v) in rims.items()}
    neighbors = incidence(reduced)
    ordinary_pairs = set()
    rim_pairs = set()
    for u, ns in neighbors.items():
        if u not in ports and len(ns) == 2:
            ordinary_pairs.add(tuple(sorted((ns[0][1], ns[1][1]))))
    for edge, (u, v) in rims.items():
        if colors[edge] == 2 and neighbors[u] and neighbors[v]:
            a, b = neighbors[u][0][1], neighbors[v][0][1]
            if a != b:
                rim_pairs.add(tuple(sorted((a, b))))

    links = dict(enumerate(sorted(ordinary_pairs | rim_pairs)))
    rim_links = {link for link, pair in links.items() if pair in rim_pairs}
    auxiliary = incidence(links)
    for edge in reduced:
        auxiliary[edge]
    for component in vertex_components(auxiliary):
        start = next((edge for edge in component if len(auxiliary[edge]) < 2), None)
        cut = None
        if start is None:
            start, cut = next((edge, link) for edge in component
                              for _, link in auxiliary[edge] if link in rim_links)
        order = [start]
        vertex = start
        previous = cut
        while True:
            step = next(((v, link) for v, link in auxiliary[vertex] if link != previous
                         and link != cut), None)
            if step is None:
                break
            vertex, previous = step
            order.append(vertex)
        word = [3 + i % 3 for i in range(len(order))]
        if cut is not None and len(order) % 3 == 1:
            word[-1] = 4
        colors.update(zip(order, word, strict=True))
    return colors


def closed_steps(color, length):
    """A closed walk with a prescribed first color on three colors."""
    others = [candidate for candidate in range(3, 6) if candidate != color]
    if length % 2:
        return [color, *others, color] + [others[0], color] * ((length - 3) // 2)
    return [color] + [others[0], color] * (length // 2)


def restore_threads(rims, reduced, threads, core_colors):
    neighbors = incidence(rims | reduced)
    colors = {edge: core_colors[edge] for edge in rims}
    for key, (singles, doubles) in threads.items():
        color = core_colors[key]
        length = len(doubles)
        if not length:
            colors[key] = color
            continue

        u, v = reduced[key]
        left = {core_colors[edge] for _, edge in neighbors[u] if edge != key}
        right = {core_colors[edge] for _, edge in neighbors[v] if edge != key}
        word = [color, color] if length == 1 else closed_steps(color, length)
        colors.update(zip(singles, word, strict=True))
        for i, pair in enumerate(doubles):
            forbidden = {word[i], word[i + 1]}
            if i == 0:
                forbidden.update(left)
            if i == length - 1:
                forbidden.update(right)
            allowed = [candidate for candidate in range(6) if candidate not in forbidden]
            assert len(allowed) >= 2
            colors.update(zip(pair, allowed[:2], strict=True))
    return colors


def color_threads(edges, squares):
    """Return colors in edge-ID order for the supplied cover."""
    edges = dict(enumerate(edges))
    neighbors = incidence(edges)
    if any(u == v for u, v in edges.values()) or any(len(ns) > 3 for ns in neighbors.values()):
        raise ValueError("expected a loopless subcubic multigraph")

    ports = set()
    rims = {}
    opposite = defaultdict(list)
    for a, b, c, d in squares:
        corners = {a, b, c, d}
        if len(corners) != 4 or ports & corners:
            raise ValueError("expected vertex-disjoint squares")
        ports.update(corners)
        opposite[a].extend([(a, c), (b, d)])
        for u, v in [(a, b), (b, c), (c, d), (d, a)]:
            edge = next((i for w, i in neighbors.get(u, ()) if w == v), None)
            if edge is None:
                raise ValueError("missing square edge")
            rims[edge] = (u, v)

    colors = {}
    leaf = count(max(neighbors, default=-1) + 1)
    virtual_edge = count(len(edges))
    for component in vertex_components(neighbors):
        edge_ids = {edge for v in component for _, edge in neighbors[v]}
        local_rims = {edge: rims[edge] for edge in sorted(edge_ids) if edge in rims}
        exterior = {edge: edges[edge] for edge in sorted(edge_ids) if edge not in rims}
        bundles = defaultdict(list)
        for edge, pair in exterior.items():
            bundles[tuple(sorted(pair))].append(edge)
        paired = {v for pair, bundle in bundles.items() if len(bundle) >= 2 for v in pair}
        if any(len(neighbors[v]) == 3 and v not in ports and v not in paired for v in component):
            raise ValueError("a degree-three vertex is uncovered")

        if not local_rims:
            color_standalone(bundles, colors)
            continue

        reduced, threads = compress_threads(exterior, bundles, leaf, virtual_edge)
        local_opposites = [pair for v in component for pair in opposite[v]]
        core_colors = color_reduced(local_rims, local_opposites, reduced)
        colors.update(restore_threads(local_rims, reduced, threads, core_colors))
    return [colors[edge] for edge in edges]


def thread(start, end, count, first):
    edges = []
    for u in range(first, first + 2 * count, 2):
        edges.extend([(start, u), (u, u + 1), (u, u + 1)])
        start = u + 1
    return [*edges, (start, end)]


def replay():
    square = (0, 1, 2, 3)
    second = (4, 5, 6, 7)
    rim = [(0, 1), (1, 2), (2, 3), (3, 0)]
    rims = rim + [(u + 4, v + 4) for u, v in rim]
    c5 = [(i, (i + 1) % 5) for i in range(5)]
    cases = [
        ("parallel rim", rim + [(1, 0)], [square]),
        ("different attachments", rim + [(0, 4), (1, 4), (2, 5), (5, 6)], [square]),
        ("three-edge exterior path", rim + [(0, 4), (4, 5), (5, 1)], [square]),
        ("four-edge exterior path across a color-2 rim edge",
         rim + [(0, 4), (4, 5), (5, 6), (6, 3)], [square]),
        ("one double between ports", rim + thread(0, 1, 1, 8), [square]),
        ("two doubles between squares", rims + thread(0, 4, 2, 8), [square, second]),
        ("three doubles between squares", rims + thread(0, 4, 3, 8), [square, second]),
        ("doubled end without a stub", [(0, 4), (4, 5), (5, 4)] + rim, [square]),
        ("standalone doubled chain", thread(0, 1, 4, 2), []),
        ("standalone doubled cycle", thread(0, 0, 3, 2), []),
        ("triple parallel", [(0, 1)] * 3, []),
        ("C5", c5, []),
        ("C5 with two doubles", c5 + [(0, 1), (2, 3)], []),
        ("disconnected", rim + [(4, 5), (4, 5), (4, 5)], [square]),
    ]
    for name, edges, squares in cases:
        colors = color_threads(edges, squares)
        assert len(edges) == len(colors) and all(0 <= color < 6 for color in colors)
        assert accepts_constraints(named_constraints(edges), colors)
        assert direct_accepts(edges, colors)
        print(name, colors)


if __name__ == "__main__":
    replay()
