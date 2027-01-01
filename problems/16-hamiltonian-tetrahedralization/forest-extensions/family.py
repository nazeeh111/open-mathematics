"""An infinite family with a fixed pentagonal opening and arbitrary depth."""

from example import structure
from pentagon import graph_from_faces, peel, table


def family(m, layers):
    assert m >= 2 and m % 2 == 0 and layers >= 2
    n = 5

    def allocate(k):
        nonlocal n
        n += k
        return list(range(n - k, n))

    disk = []

    def strip(sources, targets, lengths):
        assert len(sources) == len(lengths) and len(targets) == sum(lengths)
        j = 0
        for i, (x, w) in enumerate(zip(sources, lengths)):
            y = sources[(i + 1) % len(sources)]
            for d in range(j, j + w - 1):
                disk.append([x, targets[d], targets[d + 1]])
            j += w
            disk.append([x, y, targets[j % len(targets)], targets[j - 1]])

    b = 5 * m
    old = allocate(b)
    strip(list(range(5)), old, [m] * 5)
    for _ in range(layers - 1):
        nxt = allocate(b)
        strip(old, nxt, [1] * b)
        old = nxt
    width = (b - 4) // 2
    first, second = allocate(width), allocate(width)
    inside = first + second[::-1]
    sizes = [2] + [1] * (width - 2) + [2]
    strip(inside, old, 2 * sizes)
    for j in range(width - 1):
        disk.append([first[j], first[j + 1], second[j + 1], second[j]])
    assert sum(len(f) == 3 for f in disk) == b - 1

    N = n
    graph = graph_from_faces(n, disk)
    assert all(len(row) == 4 for row in graph[5:])
    triangles = []
    virtual = set()
    cap = allocate(1)[0]
    for f in disk + [list(range(5))]:
        if len(f) == 3:
            triangles.append(f)
            continue
        if len(f) == 4:
            c = allocate(1)[0]
            virtual.add(c)
        else:
            c = cap
        for u, v in zip(f, f[1:] + f[:1]):
            triangles.append([u, v, c])
    assert N == (layers + 1) * b + 1
    assert n == N + 1 + len(virtual)
    assert len(virtual) == layers * b + b // 2 - 2
    return graph, triangles, n, virtual, cap, inside


def check():
    for m, layers in [(2, 2), (4, 2), (2, 12), (6, 4), (8, 5)]:
        H, T, n, V, q, Y = family(m, layers)
        G = structure(n, T, V, q)
        dist = {q: 0}
        todo = [q]
        for x in todo:
            for y in G[x] - dist.keys():
                todo.append(y)
                dist[y] = dist[x] + 1
        assert min(dist[y] for y in Y) == layers + 2
        core, high, removed = peel(H, set(range(5)))
        assert not high and not removed and core == H
        assert len(table(H)) == 20
        print(m, layers, "sites", n, "quadrangles", len(V), "distance", layers + 2)


if __name__ == "__main__":
    check()
