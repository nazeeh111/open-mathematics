"""Extend a list coloring by induced forests.

Vertices are the integers 0,...,n-1. Each graph is a list of neighbor sets.
For extendible, prescribe a dictionary of precolored vertices and a set of
allowed colors at each remaining vertex. Use nonempty lists and simple
undirected graphs. No degree bound is imposed on precolored vertices.
"""

import itertools
from collections import Counter, defaultdict


def components(vertices, graph):
    remaining = set(vertices)
    while remaining:
        todo = [min(remaining)]
        remaining.remove(todo[0])
        for x in todo:
            for y in sorted(graph[x] & remaining):
                remaining.remove(y)
                todo.append(y)
        yield set(todo)


def roots(graph, colors):
    """Terminal names, or None if a precolored class contains a cycle."""
    parent = {x: x for x in colors}

    def top(x):
        while parent[x] != x:
            x = parent[x]
        return x

    for v in colors:
        for w in graph[v] & colors.keys():
            if w >= v or colors[v] != colors[w]:
                continue
            a, b = top(v), top(w)
            if a == b:
                return None
            parent[b] = a
    return {v: top(v) for v in colors}


def blocks(vertices, graph):
    """Find the blocks in a connected component by depth-first search."""
    root = min(vertices)
    if len(vertices) == 1:
        return [vertices]
    parent = {root: None}
    start = {root: 0}
    low = {root: 0}
    todo = [(root, iter(sorted(graph[root] & vertices)))]
    edges = []
    result = []
    while todo:
        x, candidates = todo[-1]
        y = next(candidates, None)
        if y is None:
            todo.pop()
            v = parent[x]
            if v is None:
                continue
            low[v] = min(low[v], low[x])
            if low[x] >= start[v]:
                block = set()
                while True:
                    edge = edges.pop()
                    block.update(edge)
                    if edge == (v, x):
                        break
                result.append(block)
        elif y not in start:
            start[y] = low[y] = len(start)
            edges.append((x, y))
            parent[y] = x
            todo.append((y, iter(sorted(graph[y] & vertices))))
        elif y != parent[x] and start[y] < start[x]:
            edges.append((x, y))
            low[x] = min(low[x], start[y])
    assert not edges and set(start) == set(vertices)
    return result


def shape(block, graph):
    degree = {len(graph[v] & block) for v in block}
    if degree == {len(block) - 1}:
        return "clique"
    if degree == {2}:
        return "cycle"
    return None


def path_order(block, graph, v):
    """The chain around an odd cycle, beginning after v."""
    row = [min(graph[v] & block)]
    prev = v
    while len(row) < len(block) - 1:
        x = row[-1]
        (y,) = (graph[x] & block) - {prev}
        row.append(y)
        prev = x
    return row


def offers(vertices, graph, colors, names, lists):
    """Return sole-merger options. None indicates no merger is needed.

    A stub is the name of a terminal tree. Dummy names are negative.
    After compression their multiplicity is always exactly two at one site.
    """
    work = blocks(vertices, graph)
    stubs = {v: {c: [] for c in lists[v]} for v in vertices}
    for v in vertices:
        if len(graph[v]) < 2 * len(lists[v]):
            return None
        for w in graph[v] - vertices:
            if colors[w] not in lists[v]:
                return None
            stubs[v][colors[w]].append(names[w])

    options = set()
    dummy = -1

    def pair(u, w):
        if u != w:
            assert u >= 0 and w >= 0
            options.add(tuple(sorted((u, w))))

    while work:
        counts = Counter(v for block in work for v in block)
        block = next(b for b in work if sum(counts[v] > 1 for v in b) <= 1)
        work.remove(block)
        v = next((x for x in block if counts[x] > 1), min(block))
        if len(block) == 1:
            break
        kind = shape(block, graph)
        if not kind:
            return None
        members = sorted(block - {v})
        demands = None
        for u in members:
            if any(len(t) > 2 for t in stubs[u].values()):
                return None
            row = {c: 2 - len(t) for c, t in stubs[u].items() if len(t) < 2}
            if demands is not None and row != demands:
                return None
            demands = row
        if not demands.keys() <= lists[v]:
            return None
        if sum(demands.values()) != len(graph[v] & block):
            return None
        if kind == "cycle" and len(demands) == 2:
            if len(block) % 2 == 0:
                return None
            kind = "mixed"
            members = path_order(block, graph, v)

        for u in members:
            for c, pair_names in stubs[u].items():
                if c not in demands:
                    pair(*pair_names)
        for index, (c, count) in enumerate(demands.items()):
            if count == 2:
                stubs[v][c].extend([dummy, dummy])
                dummy -= 1
                continue
            labels = [stubs[x][c][0] for x in members]
            # For a clique every pair is legal. A chain of pairs already
            # spans them. For a mixed cycle take consecutive pairs only.
            for a, b in itertools.pairwise(labels):
                pair(a, b)
            if kind == "mixed":
                stubs[v][c].append(labels[0 if index == 0 else -1])
            else:
                # Assign the clique vertices in blocks of demands 1 or 2.
                offset = sum(list(demands.values())[:index])
                stubs[v][c].append(labels[offset])

    if any(len(t) != 2 for t in stubs[v].values()):
        return None
    for ends in stubs[v].values():
        pair(*ends)
    return options


def transversal(groups, *, labels=frozenset(), budget=None):
    """Select one option per group by shortest augmenting paths.

    Ordinary pairs represent edges of a forest. Designated extra labels
    are disjoint from those edges. Select at most budget *distinct* labels,
    taking no label twice. A failed search returns a rank obstruction.
    """
    if budget is None:
        budget = len(labels)
    assert budget >= 0
    chosen = {}
    for root in range(len(groups)):
        forest = defaultdict(list)
        held = {}
        for index, edge in chosen.items():
            if edge in labels:
                held[edge] = index
            else:
                x, y = edge
                forest[x].append((y, index))
                forest[y].append((x, index))

        def dependency(edge, forest=forest, held=held):
            # None means independent, a possibly empty set gives the
            # indices of the existing representatives in the circuit.
            if edge in labels:
                if edge in held:
                    return [held[edge]]
                if len(held) == budget:
                    return list(held.values())
                return None
            x, y = edge
            visit = [x]
            parent = {x: None}
            for u in visit:
                for v, index in forest[u]:
                    if v not in parent:
                        parent[v] = u, index
                        visit.append(v)
            if y not in parent:
                return None
            result = []
            w = y
            while w != x:
                w, index = parent[w]
                result.append(index)
            return result

        search = [root]
        via = {root: None}
        done = False
        for j in search:
            for edge in sorted(groups[j]):
                circuit = dependency(edge)
                if circuit is None:
                    chosen[j] = edge
                    while j != root:
                        j, new = via[j]
                        chosen[j] = new
                    done = True
                    break
                for index in circuit:
                    if index not in via:
                        via[index] = (j, edge)
                        search.append(index)
            if done:
                break
        if not done:
            return False, search
    return True, chosen


def extendible(graph, colors, lists):
    """Decide the extension problem by groups of terminal pairs."""
    unknown = set(range(len(graph))) - colors.keys()
    for v, row in enumerate(graph):
        assert v not in row and all(v in graph[w] for w in row)
        if v in unknown:
            assert lists[v] and len(row) <= 2 * len(lists[v])
    terms = roots(graph, colors)
    if terms is None:
        return False
    groups = []
    for comp in components(unknown, graph):
        group = offers(comp, graph, colors, terms, lists)
        if group is not None:
            groups.append(group)
    return transversal(groups)[0]


def solve(graph, colors, lists):
    """Obtain actual colors by repeated decisions, or return None."""
    if not extendible(graph, colors, lists):
        return None
    colors = colors.copy()
    for x in range(len(graph)):
        if x in colors:
            continue
        for c in sorted(lists[x]):
            colors[x] = c
            if extendible(graph, colors, lists):
                break
        else:
            raise AssertionError("No viable next color")
    assert roots(graph, colors) is not None
    return colors
