"""Restore arbitrarily placed deleted vertices using a forest with separated cut ends."""
from collections import defaultdict, deque
from itertools import combinations


def cover_by_forest(edges, holes):
    """Join components at distance at most 7. Return the grown vertex set."""
    adjacency = defaultdict(set)
    for u, v in edges:
        adjacency[u].add(v)
        adjacency[v].add(u)
    forest = set(holes)
    while True:
        unseen = forest.copy()
        components = []
        while unseen:
            root = unseen.pop()
            comp, queue = {root}, [root]
            for u in queue:
                for v in adjacency[u] & unseen:
                    unseen.remove(v)
                    comp.add(v)
                    queue.append(v)
            components.append(comp)
        path = None
        for comp in components:
            # A path may leave its initial component only once.
            parent = dict.fromkeys(comp)
            queue = deque((v, 0) for v in sorted(comp))
            while queue and path is None:
                u, dist = queue.popleft()
                if dist == 7:
                    continue
                for v in sorted(adjacency[u]):
                    if v in parent:
                        continue
                    parent[v] = u
                    if v in forest:
                        path = []
                        while u not in comp:
                            path.append(u)
                            u = parent[u]
                        break
                    queue.append((v, dist+1))
            if path is not None:
                break
        if path is None:
            return forest
        assert path
        forest.update(path)


def restore(edges, holes, old):
    from leaf_transfers import glue_tree
    from rare_color_tree import adjacency, paths_from
    holes = set(holes)
    exterior_colors = {c for (u,v), c in zip(edges, old, strict=True)
                       if u not in holes and v not in holes}
    spare = sorted(set(range(6)) - exterior_colors)
    if not spare:
        raise ValueError("The vertex-deleted graph must use at most five colors")
    forest = cover_by_forest(edges, holes)
    internal = adjacency([uv for uv in edges if set(uv) <= forest])
    unseen = forest.copy()
    result = list(old)
    exterior = [i for i,uv in enumerate(edges) if forest.isdisjoint(uv)]
    while unseen:
        _, distances = paths_from(internal, [min(unseen)])
        component = set(distances)
        unseen -= component
        ids = exterior + [i for i,uv in enumerate(edges) if not component.isdisjoint(uv)]
        local = glue_tree([edges[i] for i in ids], [old[i] for i in ids], component, spare[-1])
        for i,c in zip(ids,local):
            if old[i]!=c or not component.isdisjoint(edges[i]):
                result[i]=c
    verify_two_colors(edges,result)
    return result


def verify_two_colors(edges, colors):
    assert len(edges) == len(colors) and all(c in range(6) for c in colors)
    for a, b in combinations(range(6), 2):
        graph = defaultdict(list)
        for (u, v), c in zip(edges, colors, strict=True):
            if c in (a,b):
                graph[u].append((v,c))
                graph[v].append((u,c))
        remaining = set(graph)
        while remaining:
            root = remaining.pop()
            component, degree_sum = [root], 0
            for u in component:
                row = graph[u]
                assert len(row) == len({c for _,c in row})
                degree_sum += len(row)
                for v,_ in row:
                    if v in remaining:
                        remaining.remove(v)
                        component.append(v)
            assert degree_sum <= 6


def replay():
    try:
        verify_two_colors([(0,1)], [6])
    except AssertionError:
        pass
    else:
        raise AssertionError("Checker accepted a seventh color")
    # Pendant edges make all cycle vertices cubic. The cycle spacing makes
    # the girth bound hold, with one close pair and one isolated hole.
    n = 96
    edges = [(i,(i+1)%n) for i in range(n)] + [(i,n+i) for i in range(n)]
    colors = [i%3 for i in range(n)] + [3]*n
    verify_two_colors(edges, colors)
    for holes in [{0,6,60}, {0,7,14}, {0,8,16}]:
        old = [None if u in holes or v in holes else c for (u,v),c in zip(edges, colors)]
        forest = cover_by_forest(edges, holes)
        result = restore(edges, holes, old)
        assert holes <= forest
        verify_two_colors(edges, result)
        print('holes', sorted(holes), 'forest order', len(forest), 'verified')
    # Test every possible residual arc of a cycle of length 7k with
    # equally spaced holes. No arc avoiding the holes can have 7 vertices.
    for k in range(1,6):
        n = 7*k
        holes = set(range(0,n,7))
        assert all(any((i+j)%n in holes for j in range(7)) for i in range(n))


if __name__ == '__main__':
    replay()
