"""Check the cuboctahedron witness directly by polygon ear removal."""
from functools import cache
from itertools import combinations
import json
from pathlib import Path


def facets(rotations):
    # Choose the previous neighbor in each clockwise list.
    darts = {(v, w) for v, row in rotations.items() for w in row}
    result = []
    while darts:
        start = min(darts)
        u, v = start
        face = []
        while True:
            darts.remove((u, v))
            face.append(u)
            u, v = v, rotations[v][rotations[v].index(u) - 1]
            if (u, v) == start:
                break
        assert len(face) == len(set(face)) >= 3
        result.append(face)
    return result


def supporting_facets(points):
    result = set()
    for a, b, c in combinations(points.values(), 3):
        u = [x-y for x, y in zip(b, a)]
        v = [x-y for x, y in zip(c, a)]
        normal = [u[(i+1)%3]*v[(i+2)%3] - u[(i+2)%3]*v[(i+1)%3] for i in range(3)]
        if not any(normal):
            continue
        signs = {name: sum(t*(x-y) for t, x, y in zip(normal, p, a))
                 for name, p in points.items()}
        if min(signs.values()) == 0 or max(signs.values()) == 0:
            result.add(frozenset(name for name, h in signs.items() if h == 0))
    return result


def check_polygon(polygon, triangles):
    polygon, triangles = list(polygon), set(triangles)
    while len(polygon) > 3:
        for i, v in enumerate(polygon):
            ear = frozenset((polygon[i-1], v, polygon[(i+1) % len(polygon)]))
            if ear in triangles and sum(v in t for t in triangles) == 1:
                triangles.remove(ear)
                polygon.pop(i)
                break
        else:
            raise ValueError("polygon has no removable ear")
    assert triangles == {frozenset(polygon)}


def has_whole_facet_path(patch):
    roots = frozenset(range(len(patch)))

    @cache
    def extend(last, left):
        return not left or any(len(set(patch[last]) & set(patch[v])) == 2 and
                               extend(v, left-{v}) for v in left)

    return any(extend(s, roots-{s}) for s in roots)


def main():
    with Path(__file__).with_name("example.json").open() as source:
        data = json.load(source)
    rotations = {chr(ord('a')+i): row for i, row in enumerate(data["rotations"])}
    faces = facets(rotations)
    geometric_faces = supporting_facets(data["vertices"])
    assert geometric_faces == {frozenset(f) for f in faces}
    for f in faces:
        for v, w in zip(f, f[1:]+f[:1]):
            assert sum({v, w} <= g for g in geometric_faces) == 2
    apex = data["apex"]
    path = list(map(frozenset, data["base_triangles_in_path_order"]))
    assert all(len(t) == 3 and apex not in t for t in path)
    assert len(path) == len(set(path)) and all(len(a & b) == 2 for a, b in zip(path, path[1:]))
    patch = [f for f in faces if apex not in f]
    for t in path:
        assert sum(t <= set(f) for f in patch) == 1
    for f in patch:
        check_polygon(f, [t for t in path if t <= set(f)])
    assert all(not has_whole_facet_path([f for f in faces if v not in f]) for v in rotations)
    print(f"{len(rotations)} vertices, {len(faces)} facets, apex {apex}, {len(path)} tetrahedra")
    print("Whole-facet path fails at every apex. Triangulated patch path verified.")


if __name__ == "__main__":
    main()
