"""Check the two attachment-strip orbits on each reconstructed ID 31 input."""

import sys
from pathlib import Path

# Images of vertices 0 through 17. Both the choice of pole order and the
# orientation of the rim are allowed to reverse under a strip isomorphism.
GENERATORS = {
    3: (
        (7, 4, 2, 9, 1, 5, 6, 0, 11, 3, 14, 8, 17, 16, 10, 15, 13, 12),
        (12, 13, 15, 10, 16, 6, 5, 17, 8, 14, 3, 11, 0, 1, 9, 2, 4, 7),
    ),
    4: (
        (7, 4, 2, 9, 1, 5, 6, 0, 11, 3, 14, 8, 15, 17, 10, 12, 16, 13),
        (13, 12, 16, 10, 15, 5, 6, 17, 8, 14, 3, 11, 1, 0, 9, 4, 2, 7),
    ),
}


def check(record, line):
    fields = iter(map(int, line.split()))
    name, nf, ns = (next(fields) for _ in range(3))
    assert name == 31 and nf == 32 and ns == 6

    def read(width, count):
        return [tuple(next(fields) for _ in range(width)) for _ in range(count)]

    triangles = set(read(3, nf))
    strips = read(5, ns)
    axes = set(read(2, 5))
    assert next(fields, None) is None
    assert len(triangles) == nf and len(set(strips)) == ns and len(axes) == 5
    assert {v for face in triangles for v in face} == set(range(18))
    maps = []
    for perm in GENERATORS[record]:
        assert set(perm) == set(range(18))

        def image(row, perm=perm):
            return tuple(sorted(perm[v] for v in row))

        assert {image(t) for t in triangles} == triangles
        assert {image(e) for e in axes} == axes
        arms, directions = [], []
        for center, p, q, x, y in strips:
            img = (perm[center], *image((p, q)), *image((x, y)))
            a = strips.index(img)
            arms.append(a)
            directions.append("-" if perm[x] != strips[a][3] else "+")
        assert set(arms) == set(range(ns))
        maps.append(arms)
        print(record, "strip map", *arms, "rim directions", "".join(directions))
    orbits = []
    untreated = set(range(ns))
    while untreated:
        first = min(untreated)
        queue = [first]
        orbit = {first}
        for a in queue:
            for perm in maps:
                if perm[a] not in orbit:
                    orbit.add(perm[a])
                    queue.append(perm[a])
        untreated -= orbit
        orbits.append(sorted(orbit))
    assert orbits == [[0, 1, 4, 5], [2, 3]]
    print(record, "orbits", orbits)


if __name__ == "__main__":
    lines = Path(sys.argv[1]).read_text().splitlines()
    assert len(lines) == 7
    for record in GENERATORS:
        check(record, lines[record - 1])
