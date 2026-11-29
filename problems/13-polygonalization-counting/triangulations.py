"""Count support multiplicities by exhaustive search on a general-position fixture."""
from itertools import combinations, permutations

points = [(0, 0), (6, 0), (5, 5), (0, 4), (2, 1)]
vertices = range(len(points))
edges = list(combinations(vertices, 2))


def turn(i, j, k):
    a, b, c = [points[v] for v in (i, j, k)]
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])


def cross(e, f):
    a, b = e
    c, d = f
    return turn(a,b,c)*turn(a,b,d) < 0 and turn(c,d,a)*turn(c,d,b) < 0


def plane(graph):
    return all(not cross(e, f) for e, f in combinations(graph, 2))


assert all(turn(*t) for t in combinations(vertices, 3))
triangulations = []
for size in range(len(edges)+1):
    for subset in combinations(edges, size):
        if plane(subset) and all(any(cross(e, f) for f in subset)
                                 for e in set(edges)-set(subset)):
            triangulations.append(set(subset))
for tail in permutations(list(vertices)[1:]):
    if tail[0] > tail[-1]:
        continue
    cycle = (0,) + tail
    graph = {tuple(sorted(e)) for e in zip(cycle, cycle[1:]+cycle[:1])}
    if plane(graph):
        print(cycle, sum(graph <= t for t in triangulations))
