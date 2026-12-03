"""Construct a six-color repair across a forest cut or for a rare color at a deletion.

Colors are 0..5. An edge's index in the caller's list is its identity. The
old word has full length; entries on deleted edges are ignored. No dependencies.
"""
from collections import defaultdict, deque
from itertools import combinations

from pilot import accepts_constraints, direct_accepts, named_constraints
from forest_transfers import color_cut
from spare_surgery import apply_local, edge_layers, schedule


def adjacency(edges):
    adj = defaultdict(list)
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    return adj


def paths_from(adj, roots):
    """Breadth first predecessor and distance maps from multiple roots."""
    parent = dict.fromkeys(roots)
    depth = dict.fromkeys(parent, 0)
    queue = deque(parent)
    while queue:
        u = queue.popleft()
        for v, _ in adj[u]:
            if v not in parent:
                parent[v] = u
                depth[v] = depth[u] + 1
                queue.append(v)
    return parent, depth


def strong_forest(edges):
    """Strong five-edge-coloring of a subcubic forest (including its leaf stubs)."""
    adj = adjacency(edges)
    word = [None] * len(edges)
    visited = set()
    for root in adj:
        if root in visited:
            continue
        visited.add(root)
        queue = deque([(root, None)])
        while queue:
            u, incoming = queue.popleft()
            excluded = set()
            if incoming is not None:
                a, b = edges[incoming]
                parent = b if a == u else a
                excluded = {word[e] for _, e in adj[parent]}
            names = iter(sorted(set(range(5)) - excluded))
            for v, e in adj[u]:
                if e == incoming:
                    continue
                if v in visited:
                    raise ValueError("Interior plus cut stubs must be a forest")
                visited.add(v)
                word[e] = next(names)
                queue.append((v, e))
    return word


def check_ambient(edges, old, blank):
    if len(edges) != len(old) or blank not in range(6):
        raise ValueError("Need one entry per edge and a blank in range(6)")
    if any(u == v for u, v in edges) or any(len(row) > 3 for row in adjacency(edges).values()):
        raise ValueError("Graph must be loopless and subcubic")


def check_exterior(edges, colors):
    if any(c not in range(6) for c in colors) or not accepts_constraints(named_constraints(edges), colors):
        raise ValueError("Prescribed exterior coloring is not a proper star six-coloring")


def glue_forest(edges, old, vertices, blank=5):
    """Recolor and glue an induced forest; return the complete new word.

    Each exterior cut terminal must have just one cut edge, be at distance
    >=14 from the others outside the forest, and see no blank through N7 of
    its exterior incident edges. All old colors inside or across the cut are
    ignored. Exterior vertices need not be connected.
    """
    check_ambient(edges, old, blank)
    inside = set(vertices)
    tree_ids, ext_ids, terminals = [], [], {}
    for e, (u, v) in enumerate(edges):
        if u not in inside and v not in inside:
            ext_ids.append(e)
            continue
        tree_ids.append(e)
        if (u in inside) != (v in inside):
            x = v if u in inside else u
            if x in terminals:
                raise ValueError("An exterior vertex has two cut edges")
            terminals[x] = (e, u if u in inside else v)

    tree = [edges[e] for e in tree_ids]
    exterior = [edges[e] for e in ext_ids]
    record = [old[e] for e in ext_ids]
    check_exterior(exterior, record)
    colors = list(old)
    for e, c in zip(tree_ids, color_cut(tree, inside, {x: frozenset(record[i] for i,edge in enumerate(exterior) if x in edge) for x in terminals}, blank)):
        colors[e] = c
    adj = adjacency(exterior)
    claimed = set()
    for x, (cut, inner) in terminals.items():
        _, dist = paths_from(adj, [x])
        if any(dist.get(y, 14) < 14 for y in claimed):
            raise ValueError("Exterior terminals are too close")
        claimed.add(x)
        layers = edge_layers(exterior, x)
        if any(old[ext_ids[i]] == blank for i, d in layers.items() if d <= 7):
            raise ValueError("Requested local vacancy is occupied")
        arms = {old[ext_ids[i]] for i, d in layers.items() if d == 0}
        forbidden = {colors[e] for e in tree_ids if inner in edges[e] and e != cut}
        moves = schedule(blank, arms, colors[cut], forbidden)
        if len(moves) > 3:
            raise AssertionError("Transfer bound exceeded")
        apply_local(record, layers, moves)
    for e, c in zip(ext_ids, record):
        colors[e] = c
    if not accepts_constraints(named_constraints(edges), colors):
        raise AssertionError("Forest repair did not give a star coloring")
    return colors


def near_spare_repair(edges, old, center, blank, spokes, outside):
    exterior = [edges[i] for i in outside]
    sites = [v if u == center else u for u, v in (edges[i] for i in spokes)]
    adj = adjacency(exterior)
    for i, site in enumerate(sites):
        _, dist = paths_from(adj, [site])
        if any(dist.get(s, 6) < 6 for s in sites[i+1:]):
            raise ValueError("Simple local insertion requires separation six")
    layers = [edge_layers(exterior, s) for s in sites]
    new = [old[e] for e in outside]
    flanks = [{new[e] for e, d in layer.items() if d == 0} for layer in layers]
    for i, j in combinations(range(3), 2):
        names = sorted(set(range(6)) - {blank} - flanks[i] - flanks[j])
        if len(names) >= 2:
            break
    else:
        raise AssertionError("Three subcubic flank sets in five names must have an eligible pair")
    colors = list(old)
    colors[spokes[3-i-j]] = blank
    for k, c in zip((i,j), names):
        apply_local(new, layers[k], [(c, blank)])
        colors[spokes[k]] = c
    for e, c in zip(outside, new):
        colors[e] = c
    if not accepts_constraints(named_constraints(edges), colors):
        raise AssertionError("Local insertion failed")
    return colors


def restore_rare(edges, old, center, blank=5, trace=None):
    """Restore the deleted cubic center. Check the actual cut and local hypotheses.

    Guaranteed for a simple graph of girth >=4m+8 with 1<=m and at most m
    exterior edges of color blank. Accepts lower girth when the required actual
    distances still hold. An optional list receives the successive forest sizes.
    """
    check_ambient(edges, old, blank)
    if len({frozenset(edge) for edge in edges}) < len(edges):
        raise ValueError("Rare-color girth result assumes a simple graph")
    adj = adjacency(edges)
    spokes = [e for _, e in adj[center]]
    if len(spokes) != 3:
        raise ValueError("The deletion must have three spokes")
    outside = [e for e, edge in enumerate(edges) if center not in edge]
    check_exterior([edges[e] for e in outside], [old[e] for e in outside])
    rare = [edges[e] for e in outside if old[e] == blank]
    vertices = {center}
    limit = 4
    while True:
        parent, depth = paths_from(adj, vertices)
        close = [(depth[x], x) for edge in rare if vertices.isdisjoint(edge)
                 for x in edge if depth.get(x, limit+1) <= limit]
        if not close:
            if len(vertices) == 1:
                return near_spare_repair(edges, old, center, blank, spokes, outside)
            from leaf_transfers import glue_tree
            return glue_tree(edges, old, vertices, blank)
        _, tip = min(close)
        while tip not in vertices:
            vertices.add(tip)
            tip = parent[tip]
        if trace is not None:
            trace.append(len(vertices))
        limit = 4


def replay():
    # Three length-36 paths with shared ends, hence girth 72. H is a tree.
    edges = []
    for branch in range(3):
        path = [0] + list(range(2+35*branch, 37+35*branch)) + [1]
        edges.extend(zip(path, path[1:]))
    outside = [i for i, e in enumerate(edges) if 0 not in e]
    original = [None] * len(edges)
    for i, c in zip(outside, strong_forest([edges[e] for e in outside])):
        original[i] = c

    # Three swallowed defects at the largest allowable successive steps.
    # Index j on the first path has nearer endpoint at distance j from 0.
    for positions, expected in [([4,8,12], [5,9,13]), ([3], [4]), ([12], []), ([], [])]:
        old = original.copy()
        for i in positions:
            old[i] = 5
        trace = []
        restored = restore_rare(edges, old, 0, trace=trace)
        assert trace == expected
        assert accepts_constraints(named_constraints(edges), restored)
        print("rare edge positions", positions, "forest sizes", trace)

    # Two forest components with isolated exterior ports, checked by raw four-edge subsets.
    path = [(0,1),(1,2),(2,3),(10,11),(11,12),(12,13)]
    repaired = glue_forest(path, [0,None,None,1,None,None], {2,3,12,13})
    assert direct_accepts(path, repaired)
    try:
        glue_forest(path, [5,None,None,1,None,None], {2,3,12,13})
    except ValueError as err:
        assert "vacancy" in str(err)
    else:
        raise AssertionError("Occupied local blank was accepted")


if __name__ == "__main__":
    replay()
