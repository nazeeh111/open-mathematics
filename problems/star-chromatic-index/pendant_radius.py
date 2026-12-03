"""Sharp radius and edit count for a prescribed coloring of a 42-edge rooted tree."""
from itertools import product

from pilot import accepts_constraints, direct_accepts, named_constraints


def fixture():
    edges = []
    colors = []
    depth = [0]
    forced = {}

    def child(parent, color):
        vertex = len(depth)
        edges.append((parent, vertex))
        colors.append(color)
        depth.append(depth[parent] + 1)
        return vertex

    for a in (0, 1):
        x = child(0, a)
        d = 1 - a
        for j in (0, 1):
            t = 2 + 2*a + j
            z = child(x, t)
            target = len(edges) - 1
            y = child(z, a)
            w = child(z, d)
            k1, k2, k3 = sorted(set(range(6)) - {t, a, d})
            for k in (k1, k2):
                child(child(y, k), a)
            child(w, t)
            child(child(w, k3), d)
            # The pendant xz plus the new subtree below z. Its colors do not
            # depend on any other edge in the editable radius-two ball.
            forced[target] = list(range(target, len(edges)))

    return edges, colors, depth, forced


def cubic_block(copies=9):
    """Close the tree copies by one cycle for each common leaf position."""
    tree, old, depth, _ = fixture()
    repaired = old.copy()
    repaired[1], repaired[2] = 4, 2
    incidences = [[] for _ in depth]
    for i, (u, v) in enumerate(tree):
        incidences[u].append(i)
        incidences[v].append(i)
    leaves = [v for v in range(1, len(depth)) if len(incidences[v]) == 1]
    for v in range(1, len(depth)):
        if len(incidences[v]) != 2:
            continue
        incoming, outgoing = incidences[v]
        parent = tree[incoming][0]
        forbidden = {word[j] for word in (old, repaired) for j in incidences[parent]}
        forbidden.update((old[outgoing], repaired[outgoing]))
        color = min(set(range(6)) - forbidden)
        leaf = len(incidences)
        edge_id = len(tree)
        incidences[v].append(edge_id)
        incidences.append([edge_id])
        tree.append((v, leaf))
        old.append(color)
        repaired.append(color)
        leaves.append(leaf)
    # Reserve the same local vertex number even in the copy without this leaf.
    root_leaf = len(incidences)
    stride = root_leaf + 1
    graph, colors = [], []
    for i in range(copies):
        graph.extend((i*stride+u, i*stride+v) for u, v in tree)
        colors.extend(old if i == 0 else repaired)
        if i:
            graph.append((i*stride, i*stride+root_leaf))
            colors.append(2)
    for leaf in [*leaves, root_leaf]:
        if leaf == root_leaf:
            vertices = [i*stride+leaf for i in range(1, copies)]
            palette = [3, 4, 5]
        else:
            vertices = [i*stride+leaf for i in range(copies)]
            incoming, = incidences[leaf]
            parent = tree[incoming][0]
            disallowed = {word[j] for word in (old, repaired) for j in incidences[parent]}
            palette = sorted(set(range(6)) - disallowed)
        assert len(palette) >= 3
        size = len(vertices)
        # Both blocks start with 012 and their cyclic junctions are star.
        fours = size % 3
        threes, remainder = divmod(size-4*fours, 3)
        assert not remainder and threes >= 0
        indices = [0, 1, 2]*threes + [0, 1, 2, 1]*fours
        for j, c in enumerate(indices):
            graph.append((vertices[j], vertices[(j+1)%size]))
            colors.append(palette[c])
    return graph, colors


def replay():
    edges, colors, depth, forced = fixture()
    assert len(edges) == 42 and max(depth) == 5
    assert accepts_constraints(named_constraints(edges), colors)
    assert direct_accepts(edges, colors)
    augmented = [*edges, (0, len(depth))]
    check = named_constraints(augmented)
    ball = {i for i, (_, v) in enumerate(edges) if depth[v] <= 2}

    for target, ids in forced.items():
        assert ball.intersection(ids) == {target}
        local = named_constraints([edges[i] for i in ids])
        local_colors = [colors[i] for i in ids]
        allowed = [c for c in range(6)
                   if accepts_constraints(local, [c, *local_colors[1:]])]
        assert allowed == [colors[target]]
    # The four depth-two edges are forced even if every other edge in the
    # ball is released. Only the two depth-one edges and new pendant remain.
    roots = sorted(ball - forced.keys())
    assert len(roots) == 2 and all(depth[edges[i][1]] == 1 for i in roots)
    for first, second, pendant in product(range(6), repeat=3):
        word = [*colors, pendant]
        word[roots[0]], word[roots[1]] = first, second
        assert not accepts_constraints(check, word)

    # Independently rule out a one-edge repair anywhere, including outside
    # the ball (and zero changes when the candidate equals the old color).
    for i in range(len(edges)):
        for candidate, pendant in product(range(6), repeat=2):
            word = [*colors, pendant]
            word[i] = candidate
            assert not accepts_constraints(check, word)

    result = [*colors, 2]
    result[1], result[2] = 4, 2
    changes = [i for i in range(len(edges)) if colors[i] != result[i]]
    assert changes == [1, 2] and max(depth[edges[i][1]] for i in changes) == 3
    assert accepts_constraints(check, result) and direct_accepts(augmented, result)
    print("42 old edges; forced depth-two edge IDs", sorted(forced))
    print("minimum editable radius 3; minimum changed old edges 2")
    print("recolor IDs 1,2 to 4,2; new pendant color 2")
    block, base = cubic_block()
    original = named_constraints(block)
    assert accepts_constraints(original, base)
    adj = {}
    for u, v in block:
        adj.setdefault(u, []).append(v)
        adj.setdefault(v, []).append(u)
    assert len(adj[0]) == 2 and all(len(ns) == 3 for v,ns in adj.items() if v)
    assert len({tuple(sorted(e)) for e in block}) == len(block)
    # Every edge in a connected graph on these vertices is nonseparating.
    for u, v in block:
        seen, todo = {u}, [u]
        for x in todo:
            for y in adj[x]:
                if (x,y) in ((u,v),(v,u)) or y in seen:
                    continue
                seen.add(y)
                todo.append(y)
        assert len(seen) == len(adj)
    fresh = max(adj)+1
    base[1], base[2] = 4, 2
    assert accepts_constraints(named_constraints([*block, (0,fresh)]), [*base, 2])
    print(len(adj), "vertices in bridgeless cubic-except-root replay")


if __name__ == "__main__":
    replay()
