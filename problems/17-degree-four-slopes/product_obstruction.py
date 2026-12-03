"""Check Cartesian-product obstructions using integer unit-capacity flows."""
from itertools import combinations, product
from math import gcd


def edge(graph, a, b):
    graph.setdefault(a, set()).add(b)
    graph.setdefault(b, set()).add(a)


def four_paths(graph, source, sink):
    """Seek four units of integral flow, with unit capacity in either direction."""
    residual = {v: {w: 1 for w in ns} for v, ns in graph.items()}
    for _ in range(4):
        parent = {source: None}
        queue = [source]
        for v in queue:
            if sink in parent:
                break
            for w, capacity in residual[v].items():
                if capacity and w not in parent:
                    parent[w] = v
                    queue.append(w)
        if sink not in parent:
            return False
        w = sink
        while w != source:
            v = parent[w]
            residual[v][w] -= 1
            residual[w][v] += 1
            w = v
    return True


def perimeter(n):
    """Twice the site coordinates, so that an odd-cycle midpoint is integral."""
    width = n//2 - 1
    sites = [(2*i, 0) for i in range(width+1)]
    sites.extend((2*i, 2) for i in range(width, -1, -1))
    if n % 2:
        sites.insert(width+2, (2*width-1, 2))
    assert len(sites) == n
    return sites


def check_placement(graph, m, n):
    # Integer specialization for the finite controls. The uniform proof uses pi.
    base = 11
    a, b, c, d, xshift, yshift = [base**k for k in (1, 3, 9, 27, 81, 243)]
    strip, cycle = perimeter(m), perimeter(n)
    points = {}
    for v in graph:
        shore, i, j = v
        if shore == "s":
            x, y = strip[i]
            points[v] = (5*x+j, 5*y+2*j)
        else:
            x, y = cycle[i]
            u, w = cycle[j]
            points[v] = (5*(x+a*u+b*w)+10*xshift, 5*(y+c*u+d*w)+10*yshift)
    assert len(set(points.values())) == len(graph)
    slopes = set()
    for v in graph:
        x, y = points[v]
        for w in graph[v]:
            if v >= w:
                continue
            u, z = points[w]
            dx, dy = u-x, z-y
            factor = gcd(dx, dy)
            if dx < 0 or (dx == 0 and dy < 0):
                factor = -factor
            slopes.add((dx//factor, dy//factor))
            for other, (h, k) in points.items():
                if other in (v, w):
                    continue
                if min(x,u) <= h <= max(x,u) and min(y,z) <= k <= max(y,z):
                    assert dx*(k-y) != dy*(h-x)
    assert len(slopes) == 12
    return slopes


def check(slot_bound, grid_side):
    m = max(8, 2 * (slot_bound // 4 + 2))
    graph = {}
    for i, j, k in product(range(m), range(2), range(2)):
        edge(graph, ("s", i, j), ("s", (i+1) % m, k))
    n = grid_side + 2
    for i, j in product(range(n), repeat=2):
        edge(graph, ("t", i, j), ("t", (i+1) % n, j))
        edge(graph, ("t", i, j), ("t", i, (j+1) % n))

    ports = []
    for v in (("s", 0, 0), ("t", 0, 0)):
        neighbors = graph.pop(v)
        for w in neighbors:
            graph[w].remove(v)
        ports.append(sorted(neighbors))
    for a, b in zip(*ports):
        edge(graph, a, b)
    assert all(len(ns) == 4 for ns in graph.values())
    assert all(not (graph[v] & graph[w]) for v in graph for w in graph[v])
    source = next(iter(graph))
    assert all(four_paths(graph, source, v) for v in graph if v != source)

    fiber = set()
    for i in range(1, m):
        a, b = ("s", i, 0), ("s", i, 1)
        common = graph[a] & graph[b]
        assert len(common) >= 3
        forced = common | {a, b}
        if fiber:
            assert len(fiber & forced) >= 2
        fiber |= forced
    assert len(fiber) > slot_bound
    assert any(len(graph[v] & fiber) == 4 for v in fiber)
    grid = {("t", i, j) for i, j in product(range(1, n), repeat=2)}
    for a, b in combinations(grid, 2):
        assert (b in graph[a]) == (abs(a[1]-b[1]) + abs(a[2]-b[2]) == 1)
    slopes = check_placement(graph, m, n)
    print(f"b={slot_bound}, r={grid_side}: {len(graph)} vertices, "
          f"{len(fiber)} forced into one fiber, minimum cut 4, {len(slopes)} slopes")
    return slopes


if __name__ == "__main__":
    palette = set()
    for parameters in [(12, 3), (25, 5), (64, 8)]:
        palette.update(check(*parameters))
    assert len(palette) == 12
