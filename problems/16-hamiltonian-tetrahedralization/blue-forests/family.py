"""Check three heights of the family of plane trees with two surrounding rings.

This script checks a planar map, the choice of facet diagonals, the apex star,
and the complete order of its opposite triangles. The realization argument
for all heights and all convex realizations is in the paper.
"""

from collections import defaultdict
from itertools import pairwise


def vertices_in_component(graph, start):
    """Return graph distances from start."""
    distance, queue = {start: 0}, [start]
    for u in queue:
        for v in graph[u]:
            if v not in distance:
                distance[v] = distance[u] + 1
                queue.append(v)
    return distance


def sphere(faces):
    """Check polygonal face incidences, vertex links and Euler characteristic."""
    incident = defaultdict(list)
    adjacency = defaultdict(set)
    links = defaultdict(lambda: defaultdict(set))
    for cycle in faces:
        assert len(set(cycle)) == len(cycle) >= 3
        for i, b in enumerate(cycle):
            a, c = cycle[i-1], cycle[(i+1) % len(cycle)]
            links[b][a].add(c)
            links[b][c].add(a)
            adjacency[a].add(b)
            adjacency[b].add(a)
            incident[frozenset((a, b))].append(cycle)
    assert all(len(owner) == 2 for owner in incident.values())
    assert len(adjacency) - len(incident) + len(faces) == 2
    assert len(vertices_in_component(adjacency, 0)) == len(adjacency)
    for v, link in links.items():
        assert link.keys() == adjacency[v]
        assert all(len(pair) == 2 for pair in link.values())
        assert len(vertices_in_component(link, next(iter(link)))) == len(link)
    return adjacency


def check_connectivity(graph):
    """Five internally disjoint paths from each of five possible anchors.

    After any four deletions an anchor survives, and it reaches every other
    survivor. Each vertex has an input and an output with unit capacity.
    The search repeatedly augments a unit flow along a residual path.
    """
    n = len(graph)
    assert set(graph) == set(range(n))
    arcs = [[] for _ in range(2*n)]
    for v in graph:
        arcs[2*v].append(2*v + 1)
        arcs[2*v + 1].extend(2*w for w in graph[v])
    for source in range(5):
        for target in range(n):
            if target == source:
                continue
            start, end = 2*source + 1, 2*target
            residual = [row[:] for row in arcs]
            for _ in range(5):
                parent = [-1]*(2*n)
                parent[start] = start
                pending = [start]
                for u in pending:
                    for v in residual[u]:
                        if parent[v] < 0:
                            pending.append(v)
                            parent[v] = u
                    if parent[end] >= 0:
                        break
                assert parent[end] >= 0
                v = end
                while v != start:
                    u = parent[v]
                    residual[u].remove(v)
                    residual[v].append(u)
                    v = u


def tree_path(u, v, parent):
    """The arguments have equal depth."""
    left, right = [], []
    while u != v:
        left.append(u)
        right.append(v)
        u, v = parent[u], parent[v]
    return left + [u] + right[::-1]


def check(height):
    assert height >= 1
    m = 15*4**(height-1)
    p, root = 0, 2*m + 1
    red = list(range(1, m+1))
    green = list(range(m+1, 2*m+1))
    level, parent = [root], {}
    for depth in range(height):
        following = []
        for u in level:
            for _ in range(5 if depth == 0 else 4):
                child = root + len(parent) + 1
                parent[child] = u
                following.append(child)
        level = following
    leaves = level
    assert 3*len(leaves) == m
    top, upper, lower, bottom = [], [], [], []
    for j in range(m):
        k = (j+1) % m
        top.append((p, green[j], green[k]))
        upper.append((green[j], green[k], red[k]))
        lower.append((red[j], red[k], green[j]))
        bottom.append((leaves[j//3], red[j], red[k]))
    faces = top + upper + lower + bottom
    triangles = faces.copy()
    fans = []
    for i, v in enumerate(leaves):
        path = tree_path(leaves[i-1], v, parent)
        r = red[3*i]
        faces.append((r, *path))
        fans.append([(r, a, b) for a, b in pairwise(path)])
        triangles.extend(fans[-1])

    original = sphere(faces)
    augmented = sphere(triangles)
    check_connectivity(original)
    blue = set(parent) | {root}
    for graph, depth in ((original, height+3), (augmented, 3)):
        d = vertices_in_component(graph, p)
        assert {v for v in graph if d[v] >= 3} == blue
        assert d[root] == depth
        forest = {frozenset((v, w)) for v in blue for w in graph[v] & blue}
        assert forest == {frozenset(e) for e in parent.items()}
    d0 = vertices_in_component(original, p)
    d1 = vertices_in_component(original, root)
    assert all(d0[v] + d1[v] == height+3 for v in original)

    # Each far triangle labels the positive cell obtained by coning from red[1].
    apex = red[1]
    assert all(len(f) == 3 for f in faces if apex in f)
    far = {t for t in triangles if apex not in t}
    assert len(far) == 2*len(original) - 9
    order = fans[0][::-1]
    for j in reversed(range(3, m)):
        order.append(bottom[j])
        if j % 3 == 0:
            order.extend(fans[j//3][::-1])
    order.extend([bottom[2], lower[2], upper[1], top[1], top[0]])
    order.extend(reversed(top[2:]))
    order.append(upper[2])
    for j in range(3, m):
        order.extend([lower[j], upper[j]])
    assert len(order) == len(far) and set(order) == far
    assert all(len(set(a) & set(b)) == 2 for a, b in pairwise(order))
    print(height, len(original), len(faces), d0[root], len(order))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print("Height, vertices, facets, diameter, cells")
    for h in (1, 2, 3):
        check(h)
