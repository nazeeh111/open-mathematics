"""Construct a star five-edge-coloring from a spanning square factor.

Vertices are integers, edge IDs are positions in edges. Each square lists its
four vertices in cyclic order. Isolated vertices have no edges to color.
"""
from collections import defaultdict
from itertools import combinations, product

from pilot import accepts_constraints, direct_accepts, named_constraints


def incidence(edges):
    result = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        result[u].append((v, i))
        result[v].append((u, i))
    return result


def even_word(n):
    if n == 2:
        return [0, 1]
    sixes = int(n % 4 == 2)
    return [0, 1, 0, 2] * ((n - 6 * sixes) // 4) + [0, 1, 2, 0, 1, 2] * sixes


def color_factor(edges, squares):
    adj = incidence(edges)
    if any(u == v for u, v in edges) or any(len(ns) > 3 for ns in adj.values()):
        raise ValueError("expected a loopless subcubic multigraph")
    vertices = set()
    rim = set()
    opposite = []
    for a, b, c, d in squares:
        corners = {a, b, c, d}
        if len(corners) != 4 or vertices & corners:
            raise ValueError("expected vertex-disjoint squares")
        vertices.update(corners)
        for u, v in [(a, b), (b, c), (c, d), (d, a)]:
            candidates = [i for w, i in adj[u] if w == v]
            if not candidates:
                raise ValueError("missing square edge")
            rim.add(candidates[0])
        opposite.extend([(a, c), (b, d)])
    if set(adj) != vertices:
        raise ValueError("expected all edge endpoints to lie on squares")
    opposite.extend(e for i, e in enumerate(edges) if i not in rim)
    constraints = incidence(opposite)
    bit = {}
    for root in vertices:
        if root in bit:
            continue
        bit[root] = 0
        stack = [root]
        while stack:
            u = stack.pop()
            for v, _ in constraints[u]:
                if v in bit:
                    assert bit[v] != bit[u]
                else:
                    bit[v] = 1 - bit[u]
                    stack.append(v)

    colors = [None] * len(edges)
    cross = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        if bit[u] == bit[v]:
            colors[i] = 3 + bit[u]
        else:
            cross[u].append((v, i))
            cross[v].append((u, i))
    # Process path components from their ends before walking the cycles.
    for root in [u for u in cross if len(cross[u]) == 1] + list(cross):
        walk = []
        u = root
        while True:
            step = next(((v, i) for v, i in cross[u] if colors[i] is None), None)
            if step is None:
                break
            u, edge = step
            colors[edge] = -1
            walk.append(edge)
        if walk:
            word = even_word(len(walk)) if u == root else [j % 3 for j in range(len(walk))]
            for i, color in zip(walk, word, strict=True):
                colors[i] = color
    return colors


if __name__ == "__main__":
    ring = [tuple(range(4*i, 4*i+4)) for i in range(3)]
    rims = [(s[i], s[(i+1) % 4]) for s in ring for i in range(4)]
    joins = [(s[i+2], ring[(j+1) % 3][i]) for j, s in enumerate(ring) for i in (0, 1)]
    cases = [
        ("K4", list(combinations(range(4), 2)), [ring[0]]),
        ("parallel rim", rims[:4] + [(0, 1)], [ring[0]]),
        ("three square ring", rims + joins, ring),
        ("two disconnected squares", rims[:8], ring[:2]),
    ]
    for name, edges, squares in cases:
        colors = color_factor(edges, squares)
        assert all(0 <= c < 5 for c in colors)
        assert accepts_constraints(named_constraints(edges), colors) and direct_accepts(edges, colors)
        print(name, colors)

    subdivided = [(0, 1), (1, 2), (2, 3), (3, 0), (0, 4), (4, 2), (1, 3)]
    adj = incidence(subdivided)
    for bits in product(range(2), repeat=5):
        same = [sum(bits[v] == bits[u] for v, _ in adj[u]) for u in range(5)]
        assert any(n > 1 or len(adj[u]) - n > 2 for u, n in enumerate(same))
    print("subdivided K4: all 32 bit assignments excluded")
