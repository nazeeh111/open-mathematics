"""Exhaust the exterior path states for one pentagonal change of cone base."""

from itertools import combinations


def subsets(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def matchings(ports):
    if not ports:
        yield ()
        return
    first, *rest = ports
    yield from matchings(rest)
    for index, other in enumerate(rest):
        for remainder in matchings(rest[:index] + rest[index + 1 :]):
            yield ((first, other),) + remainder


def linear_forest(edges):
    parent, degree = {}, {}

    def root(vertex):
        while vertex in parent:
            vertex = parent[vertex]
        return vertex

    for a, b in edges:
        degree[a] = degree.get(a, 0) + 1
        degree[b] = degree.get(b, 0) + 1
        x, y = root(a), root(b)
        if max(degree[a], degree[b]) > 2 or x == y:
            return False
        parent[x] = y
    return True


def region(faces, apex):
    faces = [set(face) for face in faces if apex not in face]
    internal = [
        (i, j) for i, j in combinations(range(len(faces)), 2)
        if len(faces[i] & faces[j]) == 2
    ]
    # Port labels 10+i leave all triangle indices available as distinct nodes.
    ports = [(j, 10+i) for j, face in enumerate(faces) for i in range(5)
             if {i, (i+1) % 5} <= face]
    return len(faces), internal, ports


def changes(source, target):
    n, edges, ports = source
    m, new_edges, new_ports = target
    histogram = {}
    for used in subsets(sorted(p for _, p in ports)):
        fixed = tuple(e for e in ports if e[1] in used)
        candidates = new_edges + [e for e in new_ports if e[1] in used]
        for paired in matchings(used):
            old = max((len(part) + len(fixed) for part in subsets(edges)
                       if linear_forest(paired + fixed + part)), default=None)
            if old is None:
                continue
            new = max(len(part) for part in subsets(candidates)
                      if linear_forest(paired + part))
            diff = m - n + old - new
            histogram[diff] = histogram.get(diff, 0) + 1
    return sum(histogram.values()), max(histogram)


if __name__ == '__main__':
    old = [(0, 1, 2), (0, 2, 3), (0, 3, 4)]
    new = [(5, i, (i+1) % 5) for i in range(5)]
    expected = [
        ((112, 1), (142, 1)), ((1, 1), (14, 1)), ((12, 1), (14, 0)),
        ((4, 1), (14, 1)), ((4, 1), (14, 1)), ((12, 1), (14, 0))
    ]
    for index, apex in enumerate([-1, 0, 1, 2, 3, 4]):
        before, after = region(old, apex), region(new, apex)
        result = changes(before, after), changes(after, before)
        assert result == expected[index]
        print(apex, 'insertion/deletion (states, max increase)', *result)
